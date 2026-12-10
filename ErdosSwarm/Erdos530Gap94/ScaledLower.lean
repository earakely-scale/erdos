import ErdosSwarm.Erdos530Gap94.Data

/-!
# Scaled lower bound for the total score in Erdős #530

Brief W3 of `PLAN.md`. Apply the continuous lower bound (6), `ContinuousLower`, once at each
outsider, giving every seed atom the mass `R / (m v)`. Then average over the outsiders. The
average uses `R |B| / m ≥ v` and the nonnegativity of each score. Rescaled integer translations
and reflections are real isometries, so the score of `totalScore` is the score in (6).
-/

namespace ErdosSwarm.Erdos530Gap94

open Finset
open ErdosSwarm.Erdos530Gap (host)
open ErdosSwarm.Erdos530Gap103 (iso isoR)
open ErdosSwarm.Erdos530Gap96 (tent)

/-- Each score is nonnegative: the endpoint transfer costs at most `V ≤ W`. -/
theorem score_nonneg (R y z image : ℝ) : 0 ≤ score R y z image := by
  have ht : ∀ {h : ℝ}, 0 < h → ∀ x, 0 ≤ tent h x := fun hh _ =>
    div_nonneg (le_max_left _ _) hh.le
  have hV : 0 ≤ V (z - y) :=
    mul_nonneg (by norm_num) (le_min (by norm_num) (ht (by norm_num) _))
  have hVW : V (z - y) ≤ W (z - y) := by
    unfold V W
    linarith only [min_le_right (320 * 79 / 186 ^ 2) (tent (186 / 320) (z - y)),
      ht (h := 1 / 320) (by norm_num) (z - y)]
  have he : ∀ x, 0 ≤ endpoint R x ∧ endpoint R x ≤ 1 := by
    intro x
    unfold endpoint
    split_ifs with hx
    · have hmin : 0 ≤ min x (R - x) := le_min hx.1 (sub_nonneg.mpr hx.2)
      exact ⟨sq_nonneg _, pow_le_one₀ (le_max_left 0 _) (max_le (by norm_num) (by linarith))⟩
    · norm_num
  have hdiff : -1 ≤ endpoint R y - endpoint R image := by
    linarith only [(he y).1, (he image).2]
  have hprod := mul_le_mul_of_nonneg_left hdiff hV
  unfold score
  linarith only [hprod, hVW]

/-- On the rescaled host, `z ↦ z + t` translates by `R t / M`. The map `z ↦ -z + t` is the
reflection followed by translation by `R (t - 1) / M`. -/
theorem point_iso (M : ℕ) (R : ℝ) (g : Bool × ℤ) (a : ℤ) :
    point M R (iso g a) =
      isoR g.1 (if g.1 then R * ((g.2 : ℝ) - 1) / M else R * g.2 / M) (point M R a) := by
  obtain ⟨neg, t⟩ := g
  cases neg <;> simp only [iso, isoR, point, if_true, if_false, Bool.false_eq_true] <;>
    push_cast <;> ring

/-- Host points land in `[0, R]` after rescaling. -/
theorem point_mem_Icc {M : ℕ} (hM : 0 < M) {R : ℝ} (hR : 0 ≤ R) {a : ℕ} (ha : a ∈ host M) :
    point M R a ∈ Set.Icc 0 R := by
  rw [mem_Icc] at ha
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha.1
  have h2 : (a : ℝ) ≤ M := by exact_mod_cast ha.2
  simp only [point, Int.cast_natCast]
  constructor
  · exact div_nonneg (mul_nonneg hR (by linarith)) hM'.le
  · rw [div_le_iff₀ hM']
    exact mul_le_mul_of_nonneg_left (by linarith) hR

/-- W3. Apply (6) with atom mass R/(mv), once at each outsider. -/
theorem scaled_lower (_h : ContinuousLower) : ScaledLower := by
  intro M n hM hn hn4 b hb S B hS hB hcard g R v
  have hR : 0 < R := div_pos (by exact_mod_cast (by omega : 0 < n)) (by norm_num)
  have hm : 0 < m M := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)
  have hv : 0 < v := mul_pos hR hb
  set c : ℝ := R / (m M * v) with hc_def
  have hc : 0 < c := div_pos hR (mul_pos hm hv)
  have hvc : v * c = R / m M := by
    rw [hc_def]
    field_simp
  set K : ℝ := (B.card : ℝ) with hK_def
  have hK : 0 < K := lt_of_lt_of_le (mul_pos hb hm) hcard
  have hKc : 1 ≤ K * c := by
    rw [hc_def, mul_div_assoc', le_div_iff₀ (mul_pos hm hv), one_mul]
    calc m M * v = R * (b * m M) := by ring
      _ ≤ R * K := mul_le_mul_of_nonneg_left hcard hR.le
      _ = K * R := mul_comm _ _
  let r : ℕ → ℝ := fun x =>
    if (g x).1 then R * (((g x).2 : ℝ) - 1) / M else R * (g x).2 / M
  let E : ℝ := ∑ a ∈ S, ∑ k ∈ S, W (point M R a - point M R k)
  let T : ℕ → ℝ := fun x =>
    ∑ a ∈ S, score R (point M R x) (point M R a) (point M R (iso (g x) a))
  have hT : ∀ x, 0 ≤ T x := fun x => sum_nonneg fun a _ => score_nonneg _ _ _ _
  -- (6) at one outsider, with every seed atom of mass `c`.
  have hone : ∀ x ∈ B, 2 * c * S.card - R + beta ≤ c ^ 2 * E + c * T x := by
    intro x hx
    have h6 : 2 * (∑ j ∈ S, c) - R + beta ≤
        (∑ j ∈ S, ∑ k ∈ S, c * c * W (point M R j - point M R k)) +
          ∑ j ∈ S, c * score R (point M R x) (point M R j)
            (isoR (g x).1 (r x) (point M R j)) :=
      _h n hn hn4 (point M R x) (point_mem_Icc hM hR.le (hB hx)) (g x).1 (r x) S
        (fun j => point M R j) (fun _ => c) (fun j hj => point_mem_Icc hM hR.le (hS hj))
        (fun _ _ => hc.le)
    have hiso : ∀ j : ℕ, isoR (g x).1 (r x) (point M R j) = point M R (iso (g x) j) :=
      fun j => (point_iso M R (g x) j).symm
    simp only [hiso, sum_const, nsmul_eq_mul, ← mul_sum] at h6
    have hE : c * (c * E) = c ^ 2 * E := by ring
    simp only [E, T] at hE ⊢
    linarith only [h6, hE]
  -- Sum over the outsiders.
  have hsum : K * (2 * c * S.card - R + beta) ≤ K * (c ^ 2 * E) + c * ∑ x ∈ B, T x := by
    have h := sum_le_sum hone
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h
    linarith only [h]
  have hTB : 0 ≤ ∑ x ∈ B, T x := sum_nonneg fun x _ => hT x
  have h1 := mul_le_mul_of_nonneg_left hsum (sq_nonneg v)
  have h2 : v ^ 2 * c * ∑ x ∈ B, T x ≤ v ^ 2 * c * (∑ x ∈ B, T x) * (K * c) :=
    le_mul_of_one_le_right (by positivity) hKc
  have h3 : K * (2 * v * (v * c) * S.card - v ^ 2 * (R - beta)) ≤
      K * ((v * c) ^ 2 * (E + ∑ x ∈ B, T x)) := by
    linarith only [h1, h2]
  have h5 := le_of_mul_le_mul_left h3 hK
  rw [hvc] at h5
  simpa only [totalScore, E, T] using h5

end ErdosSwarm.Erdos530Gap94
