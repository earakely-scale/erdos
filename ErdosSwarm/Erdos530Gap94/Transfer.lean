import ErdosSwarm.Erdos530Gap94.Data
import ErdosSwarm.Erdos530Gap96.Discard
import ErdosSwarm.Erdos530Gap96.Energy

/-!
# Endpoint transfer at a repeated distance in Erdős #530

This proves Lemma 3, equation (5), of `experiments/erdos530/upper-slope/NOTES.md`.
Two surviving incidences of the same length exchange their endpoint terms, so
their total score is twice the kernel at that length. Each such distance is absent
from the seed. The seed and the surviving incidences can therefore share the
right-endpoint sum of the two tents.

The underlying Sidon container method is described in
[Phal and Gemini, §4](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex).
-/

namespace ErdosSwarm.Erdos530Gap94

open Finset
open ErdosSwarm.Erdos530Gap (host)
open ErdosSwarm.Erdos530Gap103 (iso)
open ErdosSwarm.Erdos530Gap96 (tent W96_tent_nonneg W96_tent_le tent_sum_le_96 energy_count)
open ErdosSwarm.Erdos530Gap96.Discard96 (natAbs_sub_eq_dist)

private theorem W_nonneg (z : ℝ) : 0 ≤ W z := by
  unfold W
  linarith only [W96_tent_nonneg (h := 1 / 320) (by norm_num) z,
    W96_tent_nonneg (h := 186 / 320) (by norm_num) z]

private theorem W_le_peak (z : ℝ) : W z ≤ W 0 := by
  unfold W
  linarith only [W96_tent_le (h := 1 / 320) (by norm_num) z,
    W96_tent_le (h := 186 / 320) (by norm_num) z]

private theorem W_sum_le {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    ∑ d ∈ Icc 1 M, W (ε * d) ≤ 1 / (2 * ε) := by
  simp only [W, sum_add_distrib, ← mul_sum]
  linarith only [tent_sum_le_96 (h := 1 / 320) (by norm_num) hε M,
    tent_sum_le_96 (h := 186 / 320) (by norm_num) hε M]

private theorem V_bounds (z : ℝ) : 0 ≤ V z ∧ V z ≤ W z := by
  have hn := W96_tent_nonneg (h := 186 / 320) (by norm_num) z
  unfold V W
  constructor
  · exact mul_nonneg (by norm_num) (le_min (by norm_num) hn)
  · linarith only [min_le_right (320 * 79 / 186 ^ 2) (tent (186 / 320) z),
      W96_tent_nonneg (h := 1 / 320) (by norm_num) z]

private theorem endpoint_bounds (R z : ℝ) : 0 ≤ endpoint R z ∧ endpoint R z ≤ 1 := by
  unfold endpoint
  split_ifs with hz
  · have hm : 0 ≤ min z (R - z) := le_min hz.1 (sub_nonneg.mpr hz.2)
    exact ⟨sq_nonneg _, pow_le_one₀ (le_max_left 0 _) (max_le (by norm_num) (by linarith))⟩
  · norm_num

/-- An even kernel on the rescaled host depends only on the natural-number distance. -/
private theorem kernel_point (K : ℝ → ℝ) (heven : ∀ z, K (-z) = K z) (M : ℕ) (R : ℝ)
    (a b : ℕ) : K (point M R a - point M R b) = K (R / M * Nat.dist a b) := by
  simp only [point, Int.cast_natCast]
  rcases le_total b a with h | h
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]
    congr 1
    ring
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, ← heven]
    congr 1
    ring

private theorem W_even (z : ℝ) : W (-z) = W z := by simp only [W, tent, abs_neg]
private theorem V_even (z : ℝ) : V (-z) = V z := by simp only [V, tent, abs_neg]

private abbrev gap (p : ℕ × ℕ) : ℕ := Nat.dist p.1 p.2

private noncomputable def incidenceScore (M : ℕ) (R : ℝ) (g : ℕ → Bool × ℤ) (p : ℕ × ℕ) : ℝ :=
  score R (point M R p.1) (point M R p.2) (point M R (iso (g p.1) p.2))

private theorem incidenceScore_at (M : ℕ) (R : ℝ) (g : ℕ → Bool × ℤ) {p : ℕ × ℕ} {d : ℕ}
    (hd : gap p = d) :
    incidenceScore M R g p = W (R / M * d) + V (R / M * d) *
      (endpoint R (point M R p.1) - endpoint R (point M R (iso (g p.1) p.2))) := by
  simp only [incidenceScore, score, kernel_point W W_even, kernel_point V V_even,
    Nat.dist_comm p.2 p.1, show Nat.dist p.1 p.2 = d from hd]

private theorem incidenceScore_le (M : ℕ) (R : ℝ) (g : ℕ → Bool × ℤ) (p : ℕ × ℕ) :
    incidenceScore M R g p ≤ 2 * W (R / M * gap p) := by
  rw [incidenceScore_at M R g rfl]
  have hdiff : endpoint R (point M R p.1) - endpoint R (point M R (iso (g p.1) p.2)) ≤ 1 :=
    (sub_le_self _ (endpoint_bounds _ _).1).trans (endpoint_bounds _ _).2
  have hv := V_bounds (R / M * gap p)
  linarith only [mul_le_mul_of_nonneg_left hdiff hv.1, hv.2]

/-- At a fixed distance there is at most one partner for any incidence. In a
two-element fibre each endpoint is the image used in its partner's score. -/
private theorem fiber_score_le {S B : Finset ℕ} {A : Finset (ℕ × ℕ)} {g : ℕ → Bool × ℤ}
    (hm : Matched S B A g) (M : ℕ) (R : ℝ) (d : ℕ) :
    ∑ p ∈ A.filter (fun p => gap p = d), incidenceScore M R g p ≤ 2 * W (R / M * d) := by
  classical
  let F := A.filter fun p => gap p = d
  change ∑ p ∈ F, _ ≤ _
  have partner {p q : ℕ × ℕ} (hp : p ∈ F) (hq : q ∈ F) (hne : p ≠ q) :
      (q.1 : ℤ) = iso (g p.1) p.2 ∧ (q.2 : ℤ) = iso (g p.1) p.1 := by
    obtain ⟨hpA, hpd⟩ := mem_filter.mp hp
    obtain ⟨hqA, hqd⟩ := mem_filter.mp hq
    apply hm.2.2 p hpA q hqA hne
    simpa only [natAbs_sub_eq_dist] using hpd.trans hqd.symm
  have hcard : F.card ≤ 2 := by
    by_contra! h
    obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := two_lt_card.mp h
    have eqQ := partner hp hq hpq
    have eqR := partner hp hr hpr
    exact hqr (Prod.ext (by exact_mod_cast eqQ.1.trans eqR.1.symm)
      (by exact_mod_cast eqQ.2.trans eqR.2.symm))
  rcases (show F.card = 0 ∨ F.card = 1 ∨ F.card = 2 by omega) with h | h | h
  · rw [card_eq_zero.mp h, sum_empty]
    exact mul_nonneg (by norm_num) (W_nonneg _)
  · obtain ⟨p, hF⟩ := card_eq_one.mp h
    have hp : p ∈ F := by simp [hF]
    rw [hF, sum_singleton, ← (mem_filter.mp hp).2]
    exact incidenceScore_le M R g p
  · obtain ⟨p, q, hpq, hF⟩ := card_eq_two.mp h
    have hp : p ∈ F := by simp [hF]
    have hq : q ∈ F := by simp [hF]
    rw [hF, sum_pair hpq, incidenceScore_at M R g (mem_filter.mp hp).2,
      incidenceScore_at M R g (mem_filter.mp hq).2, ← (partner hp hq hpq).1,
      ← (partner hq hp hpq.symm).1]
    exact le_of_eq (by ring)

/-- Reserve two copies of the kernel at each distance in `D`. The seed avoids
these distances, so setting the kernel to zero there preserves its energy. -/
private theorem seed_budget {M : ℕ} {S D : Finset ℕ} (hS : S ⊆ host M) (hD : D ⊆ Icc 1 M)
    (havoid : ∀ a ∈ S, ∀ b ∈ S, Nat.dist a b ∉ D)
    (φ : ℕ → ℝ) (hpos : ∀ d, 0 ≤ φ d) (hpeak : ∀ d, φ d ≤ φ 0) :
    (∑ a ∈ S, ∑ b ∈ S, φ (Nat.dist a b)) + 2 * ∑ d ∈ D, φ d ≤
      2 * ∑ d ∈ Icc 1 M, φ d + φ 0 * (2 * excessBound M S + S.card) := by
  classical
  let ψ (d : ℕ) := if d ∈ D then 0 else φ d
  have hD0 : 0 ∉ D := fun h => (by omega : ¬ 1 ≤ (0 : ℕ)) (mem_Icc.mp (hD h)).1
  have hψ0 : ψ 0 = φ 0 := if_neg hD0
  have hn d : 0 ≤ ψ d := by by_cases hd : d ∈ D <;> simp [ψ, hd, hpos]
  have hp d : ψ d ≤ ψ 0 := by rw [hψ0]; by_cases hd : d ∈ D <;> simp [ψ, hd, hpos, hpeak]
  have hI : (range (M + 1)).filter (0 < ·) = Icc 1 M := by
    ext d
    simp only [mem_filter, mem_range, mem_Icc]
    omega
  have hs := energy_count (B := ∅) (Good := ∅) (D := 0) (V := excessBound M S)
    ψ hn hp hS (empty_subset _) (by simp) (empty_subset _) (by simp)
    (fun _ _ => by simp) (by rw [hI, excessBound])
  have hseed : (∑ a ∈ S, ∑ b ∈ S, ψ (Nat.dist a b)) = ∑ a ∈ S, ∑ b ∈ S, φ (Nat.dist a b) :=
    sum_congr rfl fun a ha => sum_congr rfl fun b hb => if_neg (havoid a ha b hb)
  have hsum : (∑ d ∈ Icc 1 M, ψ d) = ∑ d ∈ Icc 1 M \ D, φ d := by
    rw [← sum_sdiff hD, sum_eq_zero (s := D) (fun d hd => show ψ d = 0 from if_pos hd), add_zero]
    exact sum_congr rfl fun d hd => if_neg (mem_sdiff.mp hd).2
  simp only [sum_empty, add_zero, zero_add, hseed, hψ0, hsum] at hs
  linarith only [hs, sum_sdiff (f := φ) hD]

/-- Equation (5) of the 47/50 plan. Matched distances cost at most two kernel
weights each, and each discarded incidence costs at most twice the peak. -/
theorem transfer_budget : TransferBudget := by
  classical
  intro M R S B A g hM hR hS hB hdisj hm
  let D := A.image gap
  let φ (d : ℕ) := W (R / M * d)
  have hφ0 : φ 0 = W 0 := by simp [φ]
  have hpeak d : φ d ≤ φ 0 := by rw [hφ0]; exact W_le_peak _
  have hD : D ⊆ Icc 1 M := by
    rintro d hd
    obtain ⟨⟨x, a⟩, hp, rfl⟩ := mem_image.mp hd
    obtain ⟨hx, ha⟩ := mem_product.mp (hm.1 hp)
    have hne : x ≠ a := fun e => disjoint_left.mp hdisj (e ▸ hx) ha
    have hxM := (mem_Icc.mp (hB hx)).2
    have haM := (mem_Icc.mp (hS ha)).2
    exact mem_Icc.mpr ⟨Nat.dist_pos_of_ne hne, by dsimp [gap, Nat.dist]; omega⟩
  have havoid (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S) : Nat.dist a b ∉ D := by
    rintro hd
    obtain ⟨p, hp, he⟩ := mem_image.mp hd
    apply hm.2.1 p hp a ha b hb
    simpa only [natAbs_sub_eq_dist] using he.symm
  have hs := seed_budget hS hD havoid φ (fun _ => W_nonneg _) hpeak
  have hgood : ∑ p ∈ A, incidenceScore M R g p ≤ 2 * ∑ d ∈ D, φ d := by
    rw [← sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem gap hp) (incidenceScore M R g),
      mul_sum]
    exact sum_le_sum fun d _ => fiber_score_le hm M R d
  have hbad : ∑ p ∈ (B ×ˢ S) \ A, incidenceScore M R g p ≤
      ((B ×ˢ S) \ A).card * (2 * φ 0) := by
    calc
      _ ≤ ∑ _p ∈ (B ×ˢ S) \ A, 2 * φ 0 :=
        sum_le_sum fun p _ => (incidenceScore_le M R g p).trans
          (mul_le_mul_of_nonneg_left (hpeak (gap p)) (by norm_num))
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hgrid : 2 * ∑ d ∈ Icc 1 M, φ d ≤ (M : ℝ) / R := calc
    _ ≤ 2 * (1 / (2 * (R / M))) :=
      mul_le_mul_of_nonneg_left (W_sum_le (div_pos hR hMr) M) (by norm_num)
    _ = _ := by field_simp
  have hraw : (∑ a ∈ S, ∑ b ∈ S, φ (Nat.dist a b)) + ∑ p ∈ B ×ˢ S, incidenceScore M R g p ≤
      M / R + W 0 * (2 * (((B ×ˢ S) \ A).card : ℝ) + 2 * excessBound M S + S.card) := by
    rw [← sum_sdiff hm.1]
    rw [hφ0] at hs hbad
    linarith only [hs, hgood, hbad, hgrid]
  have hscale : (R / m M) ^ 2 * (M / R) = R := by
    rw [div_pow, Real.sq_sqrt hMr.le]
    field_simp
  have h := mul_le_mul_of_nonneg_left hraw (sq_nonneg (R / m M))
  rw [mul_add _ ((M : ℝ) / R), hscale, ← mul_assoc _ (W 0)] at h
  simpa only [totalScore, kernel_point W W_even, sum_product, incidenceScore, φ] using h

end ErdosSwarm.Erdos530Gap94
