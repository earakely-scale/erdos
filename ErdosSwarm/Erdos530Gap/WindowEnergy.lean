import ErdosSwarm.Erdos530Gap.Row

/-!
# Real-width windows and missing positive differences

This is the continuous version of the sliding-window count of Phal and Gemini
(Lemma 3.2), as used in §2 of `experiments/erdos530/upper-large-deficit/NOTES.md`. Two points contribute
the length of the intersection of their intervals of window starts. The Sidon
property makes the strictly increasing pairs bijective with the represented
positive differences, including when the window width is nonintegral.
-/

namespace ErdosSwarm.Erdos530Gap.WindowAnalysis

open Finset MeasureTheory

noncomputable section

/-- A unit-height indicator on the interval of starts whose window contains `y`. -/
def box (h y : ℝ) : ℝ → ℝ := (Set.Ioc (y - h) y).indicator (fun _ => 1)

def count (M : ℕ) (S : Finset ℕ) (h t : ℝ) : ℝ :=
  ∑ a ∈ S, box h (Row.position M a) t

def tent (W : ℝ) (d : ℕ) : ℝ := max (1 - d / W) 0

def missingTent (M : ℕ) (S : Finset ℕ) (h : ℝ) : ℝ :=
  ∑ d ∈ (host M).filter (fun d => differenceStarts S d = ∅), tent (M * h) d

theorem integrable_box (h y : ℝ) : Integrable (box h y) :=
  (integrableOn_const (by simp [Real.volume_Ioc])).integrable_indicator measurableSet_Ioc

theorem integral_box {h : ℝ} (hh : 0 ≤ h) (y : ℝ) : ∫ t, box h y t = h := by
  simp [box, integral_indicator_const, Real.volume_real_Ioc, max_eq_left hh]

private lemma box_mul (h a b : ℝ) :
    (fun t => box h a t * box h b t) =
      (Set.Ioc (max (a - h) (b - h)) (min a b)).indicator (fun _ => 1) := by
  rw [← Set.Ioc_inter_Ioc]
  funext t
  by_cases ha : t ∈ Set.Ioc (a - h) a <;> by_cases hb : t ∈ Set.Ioc (b - h) b <;>
    simp [box, ha, hb]

private lemma integrable_box_mul (h a b : ℝ) : Integrable (fun t => box h a t * box h b t) := by
  rw [box_mul]
  exact (integrableOn_const (by simp [Real.volume_Ioc])).integrable_indicator measurableSet_Ioc

private lemma integral_box_mul {a b : ℝ} (hab : a ≤ b) (h : ℝ) :
    (∫ t, box h a t * box h b t) = max (h - (b - a)) 0 := by
  rw [box_mul, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc,
    max_eq_right (sub_le_sub_right hab _), min_eq_left hab, smul_eq_mul, mul_one]
  congr 1
  ring

theorem integrable_count (M : ℕ) (S : Finset ℕ) (h : ℝ) : Integrable (count M S h) :=
  integrable_finsetSum _ fun _ _ => integrable_box _ _

theorem integral_count (M : ℕ) (S : Finset ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (∫ t, count M S h t) = S.card * h := by
  unfold count
  simp [integral_finsetSum _ (fun _ _ => integrable_box _ _), integral_box hh]

private lemma count_sq (M : ℕ) (S : Finset ℕ) (h t : ℝ) :
    count M S h t ^ 2 =
      ∑ a ∈ S, ∑ b ∈ S, box h (Row.position M a) t * box h (Row.position M b) t := by
  rw [sq, count, sum_mul_sum]

theorem integrable_count_sq (M : ℕ) (S : Finset ℕ) (h : ℝ) :
    Integrable (fun t => count M S h t ^ 2) := by
  simp only [count_sq]
  exact integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => integrable_box_mul _ _ _

private lemma grid_tent_le (N : ℕ) {W : ℝ} (hW : 0 < W) :
    2 * (∑ d ∈ host N, tent W d) ≤ W := by
  have telescope (n : ℕ) : 2 * W * (∑ d ∈ host n, tent W d) ≤
      W ^ 2 - max (W - n) 0 ^ 2 := by
    induction n with
    | zero => simp [host, max_eq_left hW.le]
    | succ n ih =>
      rw [host, sum_Icc_succ_top (by omega), mul_add]
      have hs : W * tent W (n + 1) = max (W - (n + 1)) 0 := by
        rw [tent, mul_max_of_nonneg _ _ hW.le, mul_zero]
        push_cast
        congr 1
        field_simp
      have step : 2 * max (W - (n + 1)) 0 ≤ max (W - n) 0 ^ 2 - max (W - (n + 1)) 0 ^ 2 := by
        by_cases hn : 0 ≤ W - (n + 1)
        · rw [max_eq_left hn, max_eq_left (by linarith : 0 ≤ W - n)]
          nlinarith
        · rw [max_eq_right (le_of_not_ge hn)]
          nlinarith [sq_nonneg (max (W - n) 0)]
      change _ ≤ W ^ 2 - max (W - (n + 1 : ℕ)) 0 ^ 2
      push_cast
      change 2 * W * (∑ d ∈ host n, tent W d) + _ ≤ _
      linarith only [ih, hs, step]
  have hg := telescope N
  apply le_of_mul_le_mul_left (a := W) _ hW
  nlinarith only [hg, sq_nonneg (max (W - N) 0)]

private lemma triangular_sum {M : ℕ} {S : Finset ℕ} (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) (g : ℕ → ℝ) :
    (∑ a ∈ S, ∑ b ∈ S, if a < b then g (b - a) else 0) =
      ∑ d ∈ (host M).filter (fun d => differenceStarts S d ≠ ∅), g d := by
  let P := (S ×ˢ S).filter fun p => p.1 < p.2
  have memP {a b : ℕ} : (a, b) ∈ P ↔ a ∈ S ∧ b ∈ S ∧ a < b := by
    simp [P, and_assoc]
  calc
    _ = ∑ p ∈ P, g (p.2 - p.1) := by rw [sum_filter, sum_product]
    _ = _ := by
      apply sum_nbij (fun p : ℕ × ℕ => p.2 - p.1)
      · rintro ⟨a, b⟩ hp
        obtain ⟨ha, hb, hab⟩ := memP.mp hp
        have hM := (mem_Icc.mp (hS hb)).2
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
        apply nonempty_iff_ne_empty.mp
        exact ⟨a, mem_filter.mpr ⟨ha, by simpa [Nat.add_sub_of_le hab.le] using hb⟩⟩
      · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hq he
        obtain ⟨ha, hb, hab⟩ := memP.mp hp
        obtain ⟨ha', hb', hab'⟩ := memP.mp hq
        change b - a = b' - a' at he
        rcases hsid a ha a' ha' b' hb' b hb (by omega) with ⟨rfl, rfl⟩ | ⟨h, _⟩
        · rfl
        · omega
      · intro d hd
        obtain ⟨hd, hn⟩ := mem_filter.mp hd
        obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hn
        obtain ⟨ha, hb⟩ := mem_filter.mp ha
        have hpos := (mem_Icc.mp hd).1
        exact ⟨(a, a + d), memP.mpr ⟨ha, hb, by omega⟩, by simp⟩
      · intros; rfl

/-- Exact second moment, keeping both orders of each represented positive difference. -/
theorem integral_count_sq {M : ℕ} (hM : 0 < M) {S : Finset ℕ} (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) {h : ℝ} (hh : 0 < h) :
    (∫ t, count M S h t ^ 2) = S.card * h +
      2 * h * (∑ d ∈ (host M).filter (fun d => differenceStarts S d ≠ ∅), tent (M * h) d) := by
  let U (a b : ℕ) : ℝ := if a < b then tent (M * h) (b - a) else 0
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have ordered {a b : ℕ} (hab : a ≤ b) :
      (∫ t, box h (Row.position M a) t * box h (Row.position M b) t) =
        h * tent (M * h) (b - a) := by
    have mono : Row.position M a ≤ Row.position M b :=
      div_le_div_of_nonneg_right (sub_le_sub_right (by exact_mod_cast hab) _) hm.le
    rw [integral_box_mul mono, tent, mul_max_of_nonneg _ _ hh.le, mul_zero, Nat.cast_sub hab]
    unfold Row.position
    congr 1
    field_simp
    ring
  have splitPair (a b : ℕ) :
      (∫ t, box h (Row.position M a) t * box h (Row.position M b) t) =
        (if a = b then h else 0) + h * U a b + h * U b a := by
    rcases lt_trichotomy a b with hab | rfl | hba
    · simp [ordered hab.le, U, hab, hab.ne, not_lt.mpr hab.le]
    · simp [ordered (le_refl a), U, tent]
    · simp_rw [mul_comm (box h (Row.position M a) _)]
      simp [ordered hba.le, U, hba, hba.ne', not_lt.mpr hba.le]
  have diag (a : ℕ) (ha : a ∈ S) : (∑ b ∈ S, if a = b then h else 0) = h := by simp [ha]
  simp only [count_sq]
  rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum _ fun _ _ => integrable_box_mul _ _ _)]
  simp_rw [integral_finsetSum _ (fun _ _ => integrable_box_mul _ _ _), splitPair,
    sum_add_distrib, ← mul_sum]
  rw [sum_congr rfl diag, sum_comm (f := fun a b => U b a)]
  simp only [sum_const, nsmul_eq_mul]
  rw [show (∑ a ∈ S, ∑ b ∈ S, U a b) = _ from triangular_sum hS hsid (tent (M * h))]
  ring

/-- Charging the missing tents to the full positive grid gives an energy budget. -/
theorem energy_add_missing_le {M : ℕ} (hM : 0 < M) {S : Finset ℕ} (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) {h : ℝ} (hh : 0 < h) :
    (∫ t, count M S h t ^ 2) + 2 * h * missingTent M S h ≤ S.card * h + M * h ^ 2 := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have hg := mul_le_mul_of_nonneg_left (grid_tent_le M (mul_pos hm hh)) hh.le
  have hp := sum_filter_add_sum_filter_not (host M) (fun d => differenceStarts S d = ∅)
    (tent (M * h))
  rw [integral_count_sq hM hS hsid hh, missingTent]
  linarith only [hg, congrArg (fun x : ℝ => 2 * h * x) hp]

end

end ErdosSwarm.Erdos530Gap.WindowAnalysis
