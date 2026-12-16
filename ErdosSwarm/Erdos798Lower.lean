import FormalConjectures.ErdosProblems.«798»

/-!
# Erdős Problem 798: the Erdős–Purdy lower bound `t(n) ≫ n^{2/3}`

FC `erdos_798.variants.lower_bound`: `n^{2/3} = O(t(n))`, where `t(n)` is the least number of
points of `[1, n]²` whose spanned lines cover `[1, n]²`.

Proof (counting lines through one point). Let `S` be a cover with `t = |S|` points, read in `ℤ²`.
Fix `p ∈ S`. A covered point `x ≠ p` on a line `pq` (`q ∈ S`) is `p + λ r`, where `r` is the
reduced (primitive) direction of `q - p` up to sign, so `p` has at most `2t` directions `r`, and
`1 ≤ λ ≤ (n - 1) / ‖r‖∞`. At most `8k` integer vectors have `‖r‖∞ = k`, so for `M = ⌊√t⌋` the
directions with `‖r‖∞ ≤ M` contribute at most `8M(n - 1)` points and the others at most
`2t (n - 1) / (M + 1) ≤ 2(M + 1)(n - 1)`. Hence `p`'s lines cover at most `1 + (10M + 2)(n - 1)`
points (`card_on_lines_le'`), and summing over `p ∈ S` gives `n² ≤ t (1 + (10⌊√t⌋ + 2)(n - 1))`
(`cover_bound`). This yields `n² ≤ 169 t(n)³` for `n ≥ 2` (`sq_le_t_cube`), so
`n^{2/3} ≤ 6 t(n)` (`lower_bound`).
-/

namespace ErdosSwarm.Erdos798Lower

/-- Sup norm of an integer vector, as a natural number. -/
def nrm (v : ℤ × ℤ) : ℕ := max v.1.natAbs v.2.natAbs

/-- The reduced (primitive) direction of `v`. -/
def red (v : ℤ × ℤ) : ℤ × ℤ := (v.1 / (Int.gcd v.1 v.2 : ℤ), v.2 / (Int.gcd v.1 v.2 : ℤ))

lemma gcd_pos {v : ℤ × ℤ} (hv : v ≠ 0) : 0 < Int.gcd v.1 v.2 := by
  rw [Nat.pos_iff_ne_zero, Ne, Int.gcd_eq_zero_iff]
  rintro ⟨h1, h2⟩
  exact hv (Prod.ext h1 h2)

lemma eq_gcd_smul_red (v : ℤ × ℤ) : v = (Int.gcd v.1 v.2 : ℤ) • red v := by
  ext
  · simp only [red, Prod.smul_fst, smul_eq_mul]
    exact (Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)).symm
  · simp only [red, Prod.smul_snd, smul_eq_mul]
    exact (Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)).symm

lemma red_ne_zero {v : ℤ × ℤ} (hv : v ≠ 0) : red v ≠ 0 := by
  intro h
  apply hv
  rw [eq_gcd_smul_red v, h, smul_zero]

lemma gcd_red {v : ℤ × ℤ} (hv : v ≠ 0) : Int.gcd (red v).1 (red v).2 = 1 :=
  Int.gcd_div_gcd_div_gcd (gcd_pos hv)

lemma nrm_smul (c : ℕ) (w : ℤ × ℤ) : nrm ((c : ℤ) • w) = c * nrm w := by
  simp [nrm, Int.natAbs_mul, Nat.mul_max_mul_left]

/-- Two primitive vectors with zero cross product agree up to sign. -/
lemma primitive_cross {a b c d : ℤ} (h1 : Int.gcd a b = 1) (h2 : Int.gcd c d = 1)
    (h : a * d = b * c) : (a = c ∧ b = d) ∨ (a = -c ∧ b = -d) := by
  have hac : a ∣ c := by
    have : a ∣ b * c := ⟨d, h.symm⟩
    exact Int.dvd_of_dvd_mul_right_of_gcd_one this h1
  have hca : c ∣ a := by
    have : c ∣ d * a := ⟨b, by linarith⟩
    exact Int.dvd_of_dvd_mul_right_of_gcd_one this h2
  have hbd : b ∣ d := by
    have : b ∣ a * d := ⟨c, h⟩
    exact Int.dvd_of_dvd_mul_right_of_gcd_one this (by rw [Int.gcd_comm]; exact h1)
  have hdb : d ∣ b := by
    have : d ∣ c * b := ⟨a, by linarith⟩
    exact Int.dvd_of_dvd_mul_right_of_gcd_one this (by rw [Int.gcd_comm]; exact h2)
  rcases Int.natAbs_eq_natAbs_iff.1 (Int.natAbs_eq_of_dvd_dvd hac hca) with hc | hc <;>
  rcases Int.natAbs_eq_natAbs_iff.1 (Int.natAbs_eq_of_dvd_dvd hbd hdb) with hd | hd
  · exact Or.inl ⟨hc, hd⟩
  · -- a = c, b = -d
    have h2 : 2 * (a * d) = 0 := by rw [hd, ← hc] at h; linear_combination h
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left two_ne_zero) with h0 | h0
    · exact Or.inr ⟨by rw [← hc, h0]; simp, hd⟩
    · exact Or.inl ⟨hc, by rw [hd, h0]; simp⟩
  · -- a = -c, b = d
    have h2 : 2 * (b * c) = 0 := by rw [hc, ← hd] at h; linear_combination -h
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left two_ne_zero) with h0 | h0
    · exact Or.inr ⟨hc, by rw [← hd, h0]; simp⟩
    · exact Or.inl ⟨by rw [hc, h0]; simp, hd⟩
  · exact Or.inr ⟨hc, hd⟩

lemma red_eq_or {v w : ℤ × ℤ} (hv : v ≠ 0) (hw : w ≠ 0) (h : v.1 * w.2 = v.2 * w.1) :
    red v = red w ∨ red v = -red w := by
  have hv' := eq_gcd_smul_red v
  have hw' := eq_gcd_smul_red w
  set g := Int.gcd v.1 v.2
  set k := Int.gcd w.1 w.2
  have hg : (0 : ℤ) < g := by exact_mod_cast gcd_pos hv
  have hk : (0 : ℤ) < k := by exact_mod_cast gcd_pos hw
  have h' : (red v).1 * (red w).2 = (red v).2 * (red w).1 := by
    have e1 : v.1 = g * (red v).1 := by simpa using congrArg Prod.fst hv'
    have e2 : v.2 = g * (red v).2 := by simpa using congrArg Prod.snd hv'
    have e3 : w.1 = k * (red w).1 := by simpa using congrArg Prod.fst hw'
    have e4 : w.2 = k * (red w).2 := by simpa using congrArg Prod.snd hw'
    rw [e1, e2, e3, e4] at h
    have : (g * k) * ((red v).1 * (red w).2) = (g * k) * ((red v).2 * (red w).1) := by
      linarith
    exact mul_left_cancel₀ (by positivity) this
  rcases primitive_cross (gcd_red hv) (gcd_red hw) h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (Prod.ext h1 h2)
  · exact Or.inr (Prod.ext h1 h2)

/-- The box `[-k, k]²`. -/
noncomputable def box (k : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k

lemma mem_box {k : ℕ} {r : ℤ × ℤ} : r ∈ box k ↔ nrm r ≤ k := by
  simp only [box, nrm, Finset.mem_product, Finset.mem_Icc, max_le_iff]
  omega

lemma card_box (k : ℕ) : (box k).card = (2 * k + 1) ^ 2 := by
  simp only [box, Finset.card_product, Int.card_Icc]
  rw [sq]; congr 1 <;> omega

lemma nrm_eq_zero {r : ℤ × ℤ} : nrm r = 0 ↔ r = 0 := by
  simp only [nrm, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  omega

/-- `∑_{0 < ‖r‖∞ ≤ M} ⌊N / ‖r‖∞⌋ ≤ 8MN`, shell by shell. -/
lemma shell_sum (N M : ℕ) : ∑ r ∈ (box M).filter (· ≠ 0), N / nrm r ≤ 8 * M * N := by
  induction M with
  | zero =>
    apply le_of_eq
    simp only [Nat.mul_zero, Nat.zero_mul]
    apply Finset.sum_eq_zero
    intro r hr
    simp only [Finset.mem_filter, mem_box] at hr
    exact absurd (nrm_eq_zero.1 (by omega)) hr.2
  | succ M ih =>
    have hsub : (box (M + 1)).filter (· ≠ 0) ⊆ (box M).filter (· ≠ 0) ∪ (box (M + 1) \ box M) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hr ⊢
      tauto
    have hbox : box M ⊆ box (M + 1) := fun r hr => mem_box.2 (by have := mem_box.1 hr; omega)
    have hdiff : ∑ r ∈ box (M + 1) \ box M, N / nrm r = (8 * M + 8) * (N / (M + 1)) := by
      rw [Finset.sum_congr rfl (g := fun _ => N / (M + 1)), Finset.sum_const, smul_eq_mul,
        Finset.card_sdiff_of_subset hbox, card_box, card_box]
      · congr 1
        ring_nf
        omega
      · intro r hr
        rw [Finset.mem_sdiff, mem_box, mem_box] at hr
        rw [show nrm r = M + 1 by omega]
    calc ∑ r ∈ (box (M + 1)).filter (· ≠ 0), N / nrm r
        ≤ ∑ r ∈ (box M).filter (· ≠ 0) ∪ (box (M + 1) \ box M), N / nrm r :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ r ∈ (box M).filter (· ≠ 0), N / nrm r + ∑ r ∈ box (M + 1) \ box M, N / nrm r :=
          (Nat.le_add_right _ _).trans Finset.sum_union_inter.le
      _ ≤ 8 * M * N + 8 * N := by
          rw [hdiff]
          have : (M + 1) * (N / (M + 1)) ≤ N := Nat.mul_div_le N (M + 1)
          nlinarith
      _ = 8 * (M + 1) * N := by ring

/-- Split a sum over directions at sup norm `M`. -/
lemma sum_dir_le (N M : ℕ) (R : Finset (ℤ × ℤ)) (h0 : (0 : ℤ × ℤ) ∉ R) :
    ∑ r ∈ R, N / nrm r ≤ 8 * M * N + R.card * (N / (M + 1)) := by
  rw [← Finset.sum_filter_add_sum_filter_not R (fun r => nrm r ≤ M)]
  gcongr
  · calc ∑ r ∈ R.filter (fun r => nrm r ≤ M), N / nrm r
        ≤ ∑ r ∈ (box M).filter (· ≠ 0), N / nrm r := by
          apply Finset.sum_le_sum_of_subset
          intro r hr
          simp only [Finset.mem_filter] at hr ⊢
          exact ⟨mem_box.2 hr.2, fun h => h0 (h ▸ hr.1)⟩
      _ ≤ 8 * M * N := shell_sum N M
  · calc ∑ r ∈ R.filter (fun r => ¬ nrm r ≤ M), N / nrm r
        ≤ ∑ r ∈ R.filter (fun r => ¬ nrm r ≤ M), N / (M + 1) := by
          apply Finset.sum_le_sum
          intro r hr
          simp only [Finset.mem_filter] at hr
          exact Nat.div_le_div_left (by omega) (by omega)
      _ = (R.filter (fun r => ¬ nrm r ≤ M)).card * (N / (M + 1)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ R.card * (N / (M + 1)) := by
          gcongr
          exact Finset.filter_subset _ _

/-- The directions from `p` to the other points of `T`, with both signs. -/
def dirs (p : ℤ × ℤ) (T : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (T.erase p).image (fun q => red (q - p)) ∪ (T.erase p).image (fun q => -red (q - p))

lemma zero_not_mem_dirs (p : ℤ × ℤ) (T : Finset (ℤ × ℤ)) : (0 : ℤ × ℤ) ∉ dirs p T := by
  simp only [dirs, Finset.mem_union, Finset.mem_image, Finset.mem_erase, not_or, not_exists,
    not_and]
  constructor
  · intro q hq h
    exact red_ne_zero (sub_ne_zero.2 hq.1) h
  · intro q hq h
    exact red_ne_zero (sub_ne_zero.2 hq.1) (neg_eq_zero.1 h)

lemma card_dirs_le (p : ℤ × ℤ) (T : Finset (ℤ × ℤ)) : (dirs p T).card ≤ 2 * T.card := by
  unfold dirs
  calc _ ≤ ((T.erase p).image (fun q => red (q - p))).card +
        ((T.erase p).image (fun q => -red (q - p))).card := Finset.card_union_le _ _
    _ ≤ (T.erase p).card + (T.erase p).card := add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ T.card + T.card := add_le_add (Finset.card_erase_le) (Finset.card_erase_le)
    _ = 2 * T.card := by ring

/-- Points within sup distance `N` of `p` on lines through `p` spanned by `T`. -/
lemma card_on_lines_le (N : ℕ) (p : ℤ × ℤ) (T X : Finset (ℤ × ℤ))
    (hX : ∀ x ∈ X, nrm (x - p) ≤ N ∧
      (x = p ∨ ∃ q ∈ T, q ≠ p ∧ (x - p).1 * (q - p).2 = (x - p).2 * (q - p).1)) :
    X.card ≤ 1 + ∑ r ∈ dirs p T, N / nrm r := by
  classical
  have hsub : X ⊆ {p} ∪ (dirs p T).biUnion
      (fun r => (Finset.Icc 1 (N / nrm r)).image (fun l : ℕ => p + (l : ℤ) • r)) := by
    intro x hx
    obtain ⟨hN, hx | ⟨q, hqT, hqp, hcross⟩⟩ := hX x hx
    · simp [hx]
    · by_cases hxp : x = p
      · simp [hxp]
      apply Finset.mem_union_right
      have hv : x - p ≠ 0 := sub_ne_zero.2 hxp
      have hw : q - p ≠ 0 := sub_ne_zero.2 hqp
      set g := Int.gcd (x - p).1 (x - p).2 with hg
      have hgpos : 0 < g := gcd_pos hv
      have hvr := eq_gcd_smul_red (x - p)
      have hnr : 0 < nrm (red (x - p)) :=
        Nat.pos_of_ne_zero (fun h => red_ne_zero hv (nrm_eq_zero.1 h))
      have hgN : g ≤ N / nrm (red (x - p)) := by
        rw [Nat.le_div_iff_mul_le hnr]
        have := nrm_smul g (red (x - p))
        rw [← hvr] at this
        omega
      rw [Finset.mem_biUnion]
      refine ⟨red (x - p), ?_, ?_⟩
      · unfold dirs
        rcases red_eq_or hv hw hcross with h | h
        · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨q, Finset.mem_erase.2 ⟨hqp, hqT⟩, h.symm⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨q, Finset.mem_erase.2 ⟨hqp, hqT⟩, h.symm⟩)
      · rw [Finset.mem_image]
        refine ⟨g, Finset.mem_Icc.2 ⟨hgpos, hgN⟩, ?_⟩
        rw [← hvr]
        abel
  calc X.card ≤ ({p} ∪ (dirs p T).biUnion
      (fun r => (Finset.Icc 1 (N / nrm r)).image (fun l : ℕ => p + (l : ℤ) • r))).card :=
        Finset.card_le_card hsub
    _ ≤ ({p} : Finset (ℤ × ℤ)).card + ((dirs p T).biUnion
      (fun r => (Finset.Icc 1 (N / nrm r)).image (fun l : ℕ => p + (l : ℤ) • r))).card :=
        Finset.card_union_le _ _
    _ ≤ 1 + ∑ r ∈ dirs p T, N / nrm r := by
        rw [Finset.card_singleton]
        gcongr
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r _ => ?_)
        refine Finset.card_image_le.trans ?_
        simp

/-- Per point: `|X| ≤ 1 + (10M+2)N` when `|T| < (M+1)²`. -/
lemma card_on_lines_le' (N M : ℕ) (p : ℤ × ℤ) (T X : Finset (ℤ × ℤ))
    (hT : T.card < (M + 1) ^ 2)
    (hX : ∀ x ∈ X, nrm (x - p) ≤ N ∧
      (x = p ∨ ∃ q ∈ T, q ≠ p ∧ (x - p).1 * (q - p).2 = (x - p).2 * (q - p).1)) :
    X.card ≤ 1 + (10 * M + 2) * N := by
  have h1 := card_on_lines_le N p T X hX
  have h2 := sum_dir_le N M (dirs p T) (zero_not_mem_dirs p T)
  have h3 := card_dirs_le p T
  have h4 : (M + 1) * (N / (M + 1)) ≤ N := Nat.mul_div_le N (M + 1)
  have h5 : (dirs p T).card * (N / (M + 1)) ≤ 2 * (M + 1) * N := by
    calc (dirs p T).card * (N / (M + 1)) ≤ 2 * T.card * (N / (M + 1)) := by gcongr
      _ ≤ 2 * (M + 1) ^ 2 * (N / (M + 1)) := by gcongr
      _ = 2 * (M + 1) * ((M + 1) * (N / (M + 1))) := by ring
      _ ≤ 2 * (M + 1) * N := by gcongr
  nlinarith

/-- The grid `[1, n]²` in `ℤ²`. -/
noncomputable def grid (n : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n

lemma card_grid (n : ℕ) : (grid n).card = n ^ 2 := by
  simp only [grid, Finset.card_product, Int.card_Icc]
  rw [sq]; congr 1 <;> omega

/-- The counting bound in `ℤ²`: if the lines spanned by `T ⊆ [1, n]²` cover `[1, n]²`, then
`n² ≤ |T| (1 + (10 ⌊√|T|⌋ + 2)(n - 1))`. -/
lemma grid_bound (n : ℕ) (T : Finset (ℤ × ℤ)) (hTG : T ⊆ grid n)
    (hcov : ∀ x ∈ grid n, ∃ p ∈ T, ∃ q ∈ T, q ≠ p ∧
      (x - p).1 * (q - p).2 = (x - p).2 * (q - p).1) :
    n ^ 2 ≤ T.card * (1 + (10 * Nat.sqrt T.card + 2) * (n - 1)) := by
  classical
  set B := 1 + (10 * Nat.sqrt T.card + 2) * (n - 1)
  have hsub : grid n ⊆ T.biUnion (fun p => (grid n).filter (fun x => x = p ∨
      ∃ q ∈ T, q ≠ p ∧ (x - p).1 * (q - p).2 = (x - p).2 * (q - p).1)) := by
    intro x hx
    obtain ⟨p, hp, q, hq, hqp, hc⟩ := hcov x hx
    exact Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_filter.2 ⟨hx, Or.inr ⟨q, hq, hqp, hc⟩⟩⟩
  rw [← card_grid n]
  calc (grid n).card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ T, ((grid n).filter (fun x => x = p ∨
      ∃ q ∈ T, q ≠ p ∧ (x - p).1 * (q - p).2 = (x - p).2 * (q - p).1)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ T, B := by
        apply Finset.sum_le_sum
        intro p hp
        apply card_on_lines_le' (n - 1) (Nat.sqrt T.card) p T _ (Nat.lt_succ_sqrt' _)
        intro x hx
        rw [Finset.mem_filter] at hx
        refine ⟨?_, hx.2⟩
        have hpg := hTG hp
        have hxg := hx.1
        simp only [grid, Finset.mem_product, Finset.mem_Icc] at hpg hxg
        simp only [nrm, Prod.fst_sub, Prod.snd_sub, max_le_iff]
        omega
    _ = T.card * B := by rw [Finset.sum_const, smul_eq_mul]

open Erdos798 in
/-- An FC grid point has integer coordinates in `[1, n]`. -/
lemma gridPoints_iff (n : ℕ) (s : ℝ × ℝ) :
    s ∈ gridPoints n ↔ ∃ z ∈ grid n, s = ((z.1 : ℝ), (z.2 : ℝ)) := by
  constructor
  · rintro ⟨i, j, hi1, hin, hj1, hjn, rfl⟩
    refine ⟨((i : ℤ), (j : ℤ)), ?_, by simp⟩
    simp only [grid, Finset.mem_product, Finset.mem_Icc]
    omega
  · rintro ⟨z, hz, rfl⟩
    simp only [grid, Finset.mem_product, Finset.mem_Icc] at hz
    refine ⟨z.1.toNat, z.2.toNat, by omega, by omega, by omega, by omega, ?_⟩
    have h1 : ((z.1.toNat : ℕ) : ℝ) = (z.1 : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    have h2 : ((z.2.toNat : ℕ) : ℝ) = (z.2 : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [h1, h2]

/-- The embedding `ℤ² → ℝ²`. -/
def emb (z : ℤ × ℤ) : ℝ × ℝ := ((z.1 : ℝ), (z.2 : ℝ))

lemma emb_injective : Function.Injective emb := by
  intro a b h
  simp only [emb, Prod.mk.injEq, Int.cast_inj] at h
  exact Prod.ext h.1 h.2

/-- Collinearity of three points of `ℤ²`, read in `ℝ²`, gives a zero cross product. -/
lemma cross_of_collinear {x p q : ℤ × ℤ} (hpq : emb p ≠ emb q)
    (h : Collinear ℝ ({emb p, emb q, emb x} : Set (ℝ × ℝ))) :
    (x - p).1 * (q - p).2 = (x - p).2 * (q - p).1 := by
  have hm := h.mem_affineSpan_of_mem_of_ne (p₁ := emb p) (p₂ := emb q) (p₃ := emb x)
    (by simp) (by simp) (by simp) hpq
  rw [← vsub_vadd (emb x) (emb p), vadd_left_mem_affineSpan_pair] at hm
  obtain ⟨r, hr⟩ := hm
  have h1 := congrArg Prod.fst hr
  have h2 := congrArg Prod.snd hr
  simp only [emb, vsub_eq_sub, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    smul_eq_mul] at h1 h2
  have : ((x.1 - p.1) * (q.2 - p.2) : ℤ) = ((x.2 - p.2) * (q.1 - p.1) : ℤ) := by
    have : (((x.1 - p.1) * (q.2 - p.2) : ℤ) : ℝ) = (((x.2 - p.2) * (q.1 - p.1) : ℤ) : ℝ) := by
      push_cast
      rw [← h1, ← h2]
      ring
    exact_mod_cast this
  simpa using this

open Erdos798 in
/-- The counting bound for an FC line cover `S` of `[1, n]²`:
`n² ≤ |S| (1 + (10 ⌊√|S|⌋ + 2)(n - 1))`. -/
lemma cover_bound (n : ℕ) (S : Set (ℝ × ℝ)) (hS : IsLineCover n S) :
    n ^ 2 ≤ S.ncard * (1 + (10 * Nat.sqrt S.ncard + 2) * (n - 1)) := by
  classical
  set T := (grid n).filter (fun z => emb z ∈ S) with hT
  have hST : S = emb '' (T : Set (ℤ × ℤ)) := by
    ext s
    constructor
    · intro hs
      obtain ⟨z, hz, rfl⟩ := (gridPoints_iff n s).1 (hS.1 hs)
      exact ⟨z, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hz, hs⟩), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2
  have hcard : S.ncard = T.card := by
    rw [hST, Set.ncard_image_of_injective _ emb_injective, Set.ncard_coe_finset]
  rw [hcard]
  apply grid_bound n T (Finset.filter_subset _ _)
  intro x hx
  obtain ⟨p', hp', q', hq', hpq, hcol⟩ := hS.2 (emb x) ((gridPoints_iff n _).2 ⟨x, hx, rfl⟩)
  rw [hST] at hp' hq'
  obtain ⟨p, hp, rfl⟩ := hp'
  obtain ⟨q, hq, rfl⟩ := hq'
  exact ⟨p, hp, q, hq, fun h => hpq (h ▸ rfl), cross_of_collinear hpq hcol⟩

lemma triple_eq (x y : ℝ × ℝ) : ({x, y, x} : Set (ℝ × ℝ)) = {x, y} := by
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

open Erdos798 in
/-- For `n ≥ 2` the whole grid is a line cover. -/
lemma gridPoints_isLineCover {n : ℕ} (hn : 2 ≤ n) : IsLineCover n (gridPoints n) := by
  refine ⟨subset_rfl, fun x hx => ?_⟩
  have hA : ((1 : ℝ), (1 : ℝ)) ∈ gridPoints n := ⟨1, 1, le_rfl, by omega, le_rfl, by omega, by simp⟩
  have hB : ((2 : ℝ), (1 : ℝ)) ∈ gridPoints n := ⟨2, 1, by omega, hn, le_rfl, by omega, by simp⟩
  by_cases hxA : x = ((1 : ℝ), (1 : ℝ))
  · refine ⟨x, hx, ((2 : ℝ), (1 : ℝ)), hB, ?_, ?_⟩
    · rw [hxA]; simp
    · rw [triple_eq]
      exact collinear_pair ℝ _ _
  · refine ⟨x, hx, ((1 : ℝ), (1 : ℝ)), hA, hxA, ?_⟩
    rw [triple_eq]
    exact collinear_pair ℝ _ _

open Erdos798 in
/-- `n² ≤ 169 t(n)³` for `n ≥ 2`. -/
lemma sq_le_t_cube {n : ℕ} (hn : 2 ≤ n) : n ^ 2 ≤ 169 * t n ^ 3 := by
  have hne : {k | ∃ S : Set (ℝ × ℝ), IsLineCover n S ∧ S.ncard = k}.Nonempty :=
    ⟨_, gridPoints n, gridPoints_isLineCover hn, rfl⟩
  obtain ⟨S, hS, hSt⟩ := Nat.sInf_mem hne
  have h := cover_bound n S hS
  rw [hSt] at h
  change n ^ 2 ≤ t n * (1 + (10 * Nat.sqrt (t n) + 2) * (n - 1)) at h
  set T := t n
  set M := Nat.sqrt T
  have hT : 1 ≤ T := by
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · rw [h0, zero_mul] at h
      nlinarith
    · exact h0
  have hM : 1 ≤ M := Nat.le_sqrt.2 (by omega)
  have hMT : M ^ 2 ≤ T := Nat.sqrt_le' T
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  have h2 : 1 + (10 * M + 2) * m ≤ (m + 1) * (10 * M + 3) := by nlinarith
  have h3 : (m + 1) * (m + 1) ≤ (m + 1) * (T * (10 * M + 3)) := by
    calc (m + 1) * (m + 1) = (m + 1) ^ 2 := by ring
      _ ≤ T * (1 + (10 * M + 2) * m) := h
      _ ≤ T * ((m + 1) * (10 * M + 3)) := Nat.mul_le_mul_left _ h2
      _ = (m + 1) * (T * (10 * M + 3)) := by ring
  have h4 : m + 1 ≤ T * (10 * M + 3) := Nat.le_of_mul_le_mul_left h3 (by omega)
  have h5 : m + 1 ≤ 13 * (T * M) := by nlinarith
  calc (m + 1) ^ 2 ≤ (13 * (T * M)) ^ 2 := Nat.pow_le_pow_left h5 2
    _ = 169 * (T ^ 2 * M ^ 2) := by ring
    _ ≤ 169 * (T ^ 2 * T) := by gcongr
    _ = 169 * T ^ 3 := by ring

open Erdos798 in
/-- Erdős–Purdy: `n^{2/3} = O(t(n))`, with constant `6`. -/
theorem lower_bound :
    (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) =O[Filter.atTop] (fun n : ℕ => (t n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 6 (Filter.eventually_atTop.2 ⟨2, fun n hn => ?_⟩)
  have h := sq_le_t_cube hn
  have hpos : (0 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [Real.norm_of_nonneg hpos, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hcube : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (n : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hR : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) ≤ (6 * (t n : ℝ)) ^ (3 : ℕ) := by
    rw [hcube]
    have : ((n ^ 2 : ℕ) : ℝ) ≤ ((169 * t n ^ 3 : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (t n)) 3]
  exact (pow_le_pow_iff_left₀ hpos (by positivity) (by norm_num)).1 hR

end ErdosSwarm.Erdos798Lower
