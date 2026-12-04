import ErdosSwarm.Erdos530Gap.SignedCount
import ErdosSwarm.Erdos530Gap428.Coin
import Batteries.Tactic.OpenPrivate

/-!
# Counting collisions across a random cut for Erdős #530

Section 1 of `experiments/erdos530/upper-smaller-k/NOTES.md` counts all
exceptional points together. Represented displacements give seed triples as
in the fixed-orientation count. For each missing shift, the envelope charges
the weight once and counts the ordered pairs of points using that shift.
The fair coin bounds these pairs in expectation. The increments of the cut
CDF between consecutive host coordinates give an exact finite average.

The original exceptional-set argument is Lemma 4.3 of
[Phal and Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex).
-/

namespace ErdosSwarm.Erdos530Gap428

open Finset ErdosSwarm.Erdos530Gap
open private displacement missingDistances signed mem_signed represented_card_le cast_card_offDiag
  from ErdosSwarm.Erdos530Gap.SignedCount

noncomputable section

private def shiftWeight (M : ℕ) (d : ℤ) : ℝ :=
  weight (decide (0 < d)) (135 * (d.natAbs : ℝ) / M)

private lemma weight_bounds (forward : Bool) (v : ℝ) :
    0 ≤ weight forward v ∧ weight forward v ≤ 89029 / 20 := by
  let height (w : ℕ × ℚ × ℚ) : ℝ := ((if forward then w.2.1 else w.2.2 : ℚ) : ℝ)
  have heights : ∀ w ∈ windows, 0 ≤ w.2.1 ∧ 0 ≤ w.2.2 := by
    norm_num [windows, List.forall_mem_cons]
  have hheight (w) (hw : w ∈ windows) : 0 ≤ height w := by
    cases forward
    · change 0 ≤ (w.2.2 : ℝ)
      exact_mod_cast (heights w hw).2
    · change 0 ≤ (w.2.1 : ℝ)
      exact_mod_cast (heights w hw).1
  change 0 ≤ (windows.map fun w => height w * max (1 - 28 * |v| / w.1) 0).sum ∧ _
  constructor
  · apply List.sum_nonneg
    intro u hu
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    exact mul_nonneg (hheight w hw) (le_max_right _ _)
  · calc
      weight forward v ≤ (windows.map height).sum := by
        apply List.sum_le_sum
        intro w hw
        exact mul_le_of_le_one_right (hheight w hw)
          (max_le (sub_le_self _ (by positivity)) zero_le_one)
      _ ≤ _ := by cases forward <;> norm_num [height, windows]

private lemma envelope_line (w : ℝ) (j : ℕ) (hj : j < 135) :
    envelope w ≤ (j : ℝ) + w / (j + 1) :=
  inf'_le _ (mem_univ (⟨j, hj⟩ : Fin 135))

private lemma shiftWeight_peak (M : ℕ) (d : ℤ) : envelope (shiftWeight M d) ≤ (peak : ℝ) := by
  have hw : shiftWeight M d ≤ 89029 / 20 := (weight_bounds _ _).2
  have h := envelope_line (shiftWeight M d) 66 (by decide)
  norm_num [peak] at h ⊢
  linarith

/-- For a nonempty fibre of size at most 135, use the line indexed by its size
minus one. Larger fibres dominate the peak by their collision cost alone. -/
private lemma envelope_sum_le {α : Type*} (A : Finset α) (M : ℕ) (d : ℤ) :
    ∑ _x ∈ A, envelope (shiftWeight M d) ≤ (A.offDiag.card : ℝ) + shiftWeight M d := by
  have hw : 0 ≤ shiftWeight M d := (weight_bounds _ _).1
  rw [sum_const, nsmul_eq_mul, cast_card_offDiag]
  cases h : A.card with
  | zero => simpa using hw
  | succ j =>
    push_cast
    have hj : 0 < (j : ℝ) + 1 := by positivity
    by_cases hsmall : j < 135
    · calc
        _ ≤ ((j : ℝ) + 1) * (j + shiftWeight M d / (j + 1)) :=
          mul_le_mul_of_nonneg_left (envelope_line _ _ hsmall) hj.le
        _ = _ := by field_simp; ring
    · have hj' : (135 : ℝ) ≤ j := by exact_mod_cast (Nat.le_of_not_gt hsmall)
      have hle : envelope (shiftWeight M d) ≤ (j : ℝ) :=
        (shiftWeight_peak M d).trans (le_trans (by norm_num [peak]) hj')
      have hmul := mul_le_mul_of_nonneg_left hle hj.le
      linarith

private lemma sum_shiftWeight (M : ℕ) (S : Finset ℕ) :
    ∑ d ∈ signed (missingDistances M S), shiftWeight M d = missing M S := by
  let D := missingDistances M S
  have hpos {d : ℕ} (hd : d ∈ D) : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  have hdis : Disjoint (D.image (fun d : ℕ => (d : ℤ))) (D.image (fun d : ℕ => -(d : ℤ))) := by
    apply disjoint_left.mpr
    rintro _ hx hy
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    obtain ⟨e, _, he⟩ := mem_image.mp hy
    have := hpos hd
    omega
  change ∑ d ∈ signed D, shiftWeight M d = ∑ d ∈ D, W (135 * (d : ℝ) / M)
  rw [signed, sum_union hdis, sum_image (by intro a _ b _ h; simpa using h),
    sum_image (by intro a _ b _ h; simpa using h), ← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have hp : (0 : ℤ) < d := by exact_mod_cast hpos hd
  simp only [shiftWeight, W, decide_eq_true hp, decide_eq_false (not_lt.mpr (neg_nonpos.mpr hp.le)),
    Int.natAbs_neg, Int.natAbs_natCast]

private def offset (left : ℕ → Bool) (x a : ℕ) : ℤ :=
  if left x then (a : ℤ) - x else (x : ℤ) - a

private lemma offset_injective (left : ℕ → Bool) (x : ℕ) : Function.Injective (offset left x) := by
  intro a b hab
  cases h : left x <;> simp [offset, h] at hab <;> omega

private lemma offset_mem (left : ℕ → Bool) (x a : ℕ) (D : Finset ℕ) :
    offset left x a ∈ signed D ↔ displacement (x, a) ∈ signed D := by
  rw [mem_signed, mem_signed]
  cases h : left x <;> simp [offset, displacement, h]
  rw [← neg_sub (a : ℤ) x, Int.natAbs_neg]

private def witnessScore (M : ℕ) (left : ℕ → Bool) (free : Bool) (x a : ℕ) : ℝ :=
  if left x = free ∨ left a = left x then envelope (shiftWeight M (offset left x a)) else 0

/-- The represented shifts used in one outcome are among the first coordinates
of seed triples. Removing their peak allowance leaves only the missing shifts. -/
private lemma witness_sum_le {M x : ℕ} {S : Finset ℕ} (hS : S ⊆ host M)
    (hx : x ∈ exceptional M sigma S) (left : ℕ → Bool) (free : Bool) :
    (∑ a ∈ S, witnessScore M left free x a) - (peak : ℝ) * (scale M / 10000) ≤
      ∑ d ∈ signed (missingDistances M S),
        if d ∈ shifts S left free x then envelope (shiftWeight M d) else 0 := by
  obtain ⟨hx, htriple⟩ := mem_filter.mp hx
  obtain ⟨hx, hxS⟩ := mem_sdiff.mp hx
  let D := signed (missingDistances M S)
  let A := shifts S left free x
  let cost (d : ℤ) := envelope (shiftWeight M d)
  have hsum : ∑ a ∈ S, witnessScore M left free x a = ∑ d ∈ A, cost d := by
    change _ = ∑ d ∈ (S.filter (fun a => left x = free ∨ left a = left x)).image (offset left x), _
    rw [sum_image (offset_injective left x).injOn, sum_filter]
    rfl
  have hcard : (A.filter (· ∉ D)).card ≤ tripleCount S x := by
    apply le_trans _ (represented_card_le hS hx hxS)
    apply le_trans (b := ((S.filter fun a => displacement (x, a) ∉ D).image (offset left x)).card)
      _ card_image_le
    apply card_le_card
    intro d hd
    have hused : d ∈ A := (mem_filter.mp hd).1
    have hrep : d ∉ D := (mem_filter.mp hd).2
    change d ∈ (S.filter (fun a => left x = free ∨ left a = left x)).image (offset left x) at hused
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hused
    exact mem_image.mpr ⟨a, mem_filter.mpr ⟨(mem_filter.mp ha).1,
      fun h => hrep ((offset_mem left x a _).mpr h)⟩, rfl⟩
  have hp : 0 ≤ (peak : ℝ) := by norm_num [peak]
  have hrep : ∑ d ∈ A with d ∉ D, cost d ≤ (peak : ℝ) * (scale M / 10000) := calc
    _ ≤ ∑ _d ∈ A.filter (· ∉ D), (peak : ℝ) := sum_le_sum fun d _ => shiftWeight_peak M d
    _ = ((A.filter (· ∉ D)).card : ℝ) * peak := by simp
    _ ≤ (tripleCount S x : ℝ) * peak := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hp
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left htriple.le hp
  have hmiss : (A.filter (· ∈ D)) = D.filter (· ∈ A) := by ext; simp [and_comm]
  change _ ≤ ∑ d ∈ D, if d ∈ A then cost d else 0
  rw [hsum, ← sum_filter, ← hmiss, ← sum_filter_add_sum_filter_not A (· ∈ D) cost]
  linarith only [hrep]

/-- Count collisions first by their common shift and then by the ordered pair
of distinct points. Extending the shift sum to the full intersection gives
the quantity controlled by the fair-coin lemma. -/
private lemma count_collisions (D : Finset ℤ) (B : Finset ℕ) (used : ℕ → Finset ℤ) :
    ∑ d ∈ D, (B.filter (fun x => d ∈ used x)).offDiag.card ≤
      ∑ p ∈ B.offDiag, (used p.1 ∩ used p.2).card := by
  have hfilter (d : ℤ) : (B.filter (fun x => d ∈ used x)).offDiag =
      B.offDiag.filter (fun p => d ∈ used p.1 ∩ used p.2) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_offDiag, mem_inter]
    tauto
  calc
    _ = ∑ d ∈ D, ∑ p ∈ B.offDiag, if d ∈ used p.1 ∩ used p.2 then 1 else 0 := by
      simp [hfilter]
    _ = ∑ p ∈ B.offDiag, (D.filter (fun d => d ∈ used p.1 ∩ used p.2)).card := by
      rw [sum_comm]
      simp
    _ ≤ _ := sum_le_sum fun p _ => card_le_card fun d hd => (mem_filter.mp hd).2

private lemma outcome_bound {M : ℕ} {S B : Finset ℕ} (hS : S ⊆ host M)
    (hB : B ⊆ exceptional M sigma S) (left : ℕ → Bool) (free : Bool) :
    ∑ x ∈ B, ((∑ a ∈ S, witnessScore M left free x a) - (peak : ℝ) * (scale M / 10000)) ≤
      (∑ p ∈ B.offDiag, (shifts S left free p.1 ∩ shifts S left free p.2).card : ℕ) +
        missing M S := by
  let D := signed (missingDistances M S)
  let used := shifts S left free
  calc
    _ ≤ ∑ x ∈ B, ∑ d ∈ D, if d ∈ used x then envelope (shiftWeight M d) else 0 :=
      sum_le_sum fun x hx => witness_sum_le hS (hB hx) left free
    _ = ∑ d ∈ D, ∑ _x ∈ B.filter (fun x => d ∈ used x), envelope (shiftWeight M d) := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ ∑ d ∈ D, (((B.filter (fun x => d ∈ used x)).offDiag.card : ℝ) + shiftWeight M d) :=
      sum_le_sum fun d _ => envelope_sum_le _ _ _
    _ = (∑ d ∈ D, (B.filter (fun x => d ∈ used x)).offDiag.card : ℕ) + missing M S := by
      rw [sum_add_distrib, Nat.cast_sum, sum_shiftWeight]
    _ ≤ _ := add_le_add_left (by exact_mod_cast count_collisions D B used) _

private def coinScore (M : ℕ) (left : ℕ → Bool) (x a : ℕ) : ℝ :=
  (witnessScore M left true x a + witnessScore M left false x a) / 2

private lemma fixed_cut_bound (pairs : type_of% @fair_coin_pair) {M : ℕ} {S B : Finset ℕ}
    (hS : S ⊆ host M) (hsid : IsSidon (S : Set ℕ)) (hB : B ⊆ exceptional M sigma S)
    (left : ℕ → Bool) :
    ∑ x ∈ B, ((∑ a ∈ S, coinScore M left x a) - (peak : ℝ) * (scale M / 10000)) ≤
      (B.card : ℝ) * ((B.card : ℝ) - 1) + missing M S := by
  let collisions (f : Bool) (p : ℕ × ℕ) :=
    (shifts S left f p.1 ∩ shifts S left f p.2).card
  have hc : (∑ p ∈ B.offDiag, collisions true p) + (∑ p ∈ B.offDiag, collisions false p) ≤
      B.offDiag.card * 2 := by
    rw [← sum_add_distrib]
    simpa using sum_le_sum (s := B.offDiag) fun p hp => pairs S hsid left (mem_offDiag.mp hp).2.2
  have hT := outcome_bound hS hB left true
  have hF := outcome_bound hS hB left false
  have hc' : ((∑ p ∈ B.offDiag, collisions true p : ℕ) : ℝ) +
      (∑ p ∈ B.offDiag, collisions false p : ℕ) ≤ (B.offDiag.card : ℝ) * 2 := by
    exact_mod_cast hc
  dsimp only [collisions] at hc'
  rw [cast_card_offDiag] at hc'
  simp only [coinScore, ← sum_div, sum_add_distrib, sum_sub_distrib] at hT hF ⊢
  linarith only [hT, hF, hc']

private lemma pos_lt {M x a : ℕ} (hM : 0 < M) (h : x < a) : pos M x < pos M a := by
  unfold pos Row.position
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right
    (sub_lt_sub_right (by exact_mod_cast h) _) (by exact_mod_cast hM)) (by norm_num)

private lemma oriented_scores (M : ℕ) {x a : ℕ} (h : x < a) :
    envelope (shiftWeight M ((a : ℤ) - x)) = g true (pos M a - pos M x) ∧
    envelope (shiftWeight M ((x : ℤ) - a)) = g false (pos M a - pos M x) := by
  have hscale : pos M a - pos M x = 135 * ((a - x : ℕ) : ℝ) / M := by
    rw [Nat.cast_sub h.le]
    unfold pos Row.position
    ring
  have hp : 0 < (a : ℤ) - x := by omega
  have hn : ¬ 0 < (x : ℤ) - a := by omega
  simp only [g, shiftWeight, hscale, decide_eq_true hp, decide_eq_false hn,
    Int.natAbs_natCast_sub_natCast_of_ge h.le, Int.natAbs_natCast_sub_natCast_of_le h.le,
    and_self]

/-- Cut cell k puts the first k host points on the left. Its probability
is the increment of the clipped CDF between host coordinates k and k+1. -/
private def cutLeft (k n : ℕ) : Bool := !decide (k < n)

private def cutMass (M k : ℕ) : ℝ := cdf (pos M (k + 1)) - cdf (pos M k)

private lemma cutMass_nonneg {M : ℕ} (hM : 0 < M) (k : ℕ) : 0 ≤ cutMass M k := by
  apply sub_nonneg.mpr
  unfold cdf
  apply min_le_min_left
  apply max_le_max_left
  exact div_le_div_of_nonneg_right (sub_le_sub_right (pos_lt hM (Nat.lt_succ_self k)).le _)
    (by norm_num)

private lemma prefix_mass (M n : ℕ) : ∑ k ∈ range n, cutMass M k = cdf (pos M n) := by
  have h : pos M 0 ≤ 0 := by
    unfold pos Row.position
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have hz : cdf (pos M 0) = 0 := by
    rw [cdf, max_eq_left (show (pos M 0 - 19) / 97 ≤ 0 by linarith), min_eq_right zero_le_one]
  exact (sum_range_sub (fun k => cdf (pos M k)) n).trans (by rw [hz, sub_zero])

private lemma total_mass {M : ℕ} (hM : 0 < M) : ∑ k ∈ range (M + 1), cutMass M k = 1 := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have hend : 1 ≤ (((M + 1 : ℕ) : ℝ) - 1 / 2) / M := by
    apply (le_div_iff₀ hm).mpr
    push_cast
    linarith
  have h : 135 ≤ pos M (M + 1) := by unfold pos Row.position; linarith only [hend]
  rw [prefix_mass, cdf]
  exact min_eq_left ((show 1 ≤ (pos M (M + 1) - 19) / 97 by linarith).trans (le_max_right _ _))

private def rightOf (k n : ℕ) : ℝ := if k < n then 1 else 0

private lemma right_mass {M n : ℕ} (hn : n ≤ M) :
    ∑ k ∈ range (M + 1), cutMass M k * rightOf k n = cdf (pos M n) := by
  have hr : (range (M + 1)).filter (fun k => k < n) = range n := by
    ext k
    simp only [mem_filter, mem_range]
    omega
  simp only [rightOf, mul_ite, mul_one, mul_zero, ← sum_filter, hr, prefix_mass]

private lemma affine_average {M x a : ℕ} (hM : 0 < M) (hx : x ≤ M) (ha : a ≤ M)
    (c b e : ℝ) :
    ∑ k ∈ range (M + 1), cutMass M k * (c + rightOf k x * b + rightOf k a * e) =
      c + cdf (pos M x) * b + cdf (pos M a) * e := by
  simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul, total_mass hM,
    right_mass hx, right_mass ha, one_mul]

/-- The expected score of one witness. On the interval between x and a only
the free side can use the witness, so its coefficient there is one half. -/
private lemma average_coinScore {M x a : ℕ} (hM : 0 < M) (hx : x ≤ M) (ha : a ≤ M) (hne : x ≠ a) :
    ∑ k ∈ range (M + 1), cutMass M k * coinScore M (cutLeft k) x a =
      localScore (pos M x) (pos M a) := by
  rcases lt_or_gt_of_ne hne with h | h
  · let u := g true (pos M a - pos M x)
    let v := g false (pos M a - pos M x)
    obtain ⟨hf, hr⟩ := oriented_scores M h
    have hcoin (k : ℕ) : coinScore M (cutLeft k) x a =
        u + rightOf k x * (v - u / 2) + rightOf k a * (-u / 2) := by
      by_cases h₁ : k < x <;> by_cases h₂ : k < a <;> first
      | omega
      | simp [coinScore, witnessScore, offset, cutLeft, rightOf, h₁, h₂, hf, hr, u, v] <;> ring
    simp_rw [hcoin]
    rw [affine_average hM hx ha, localScore, if_pos (pos_lt hM h)]
    dsimp only [u, v]
    ring
  · let u := g true (pos M x - pos M a)
    let v := g false (pos M x - pos M a)
    obtain ⟨hf, hr⟩ := oriented_scores M h
    have hcoin (k : ℕ) : coinScore M (cutLeft k) x a =
        v + rightOf k x * (u / 2 - v) + rightOf k a * (u / 2) := by
      by_cases h₁ : k < x <;> by_cases h₂ : k < a <;> first
      | omega
      | simp [coinScore, witnessScore, offset, cutLeft, rightOf, h₁, h₂, hf, hr, u, v]
    simp_rw [hcoin]
    rw [affine_average hM hx ha, localScore, if_neg (not_lt.mpr (pos_lt hM h).le),
      if_pos (pos_lt hM h)]
    dsimp only [u, v]
    ring

/-- For every subset of the exceptional points, its total expected score
after the seed-triple allowance is bounded by its ordered pairs of distinct
points and one copy of the missing-difference weight for the whole host. -/
theorem cut_collision_le (pairs : type_of% @fair_coin_pair)
    {M : ℕ} {S B : Finset ℕ} (hM : 0 < M) (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) (hB : B ⊆ exceptional M sigma S) :
    ∑ x ∈ B, (score M S x - (peak : ℝ) * (scale M / 10000)) ≤
      (B.card : ℝ) * ((B.card : ℝ) - 1) + missing M S := by
  have hscore (x : ℕ) (hx : x ∈ B) :
      ∑ k ∈ range (M + 1), cutMass M k * (∑ a ∈ S, coinScore M (cutLeft k) x a) =
        score M S x := by
    obtain ⟨hxH, hxS⟩ := mem_sdiff.mp (mem_filter.mp (hB hx)).1
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a ha => average_coinScore hM (mem_Icc.mp hxH).2
      (mem_Icc.mp (hS ha)).2 (ne_of_mem_of_not_mem ha hxS).symm
  let allowance := (peak : ℝ) * (scale M / 10000)
  calc
    _ = ∑ k ∈ range (M + 1), cutMass M k *
        ∑ x ∈ B, ((∑ a ∈ S, coinScore M (cutLeft k) x a) - allowance) := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x hx => ?_
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, total_mass hM, one_mul, hscore x hx, allowance]
    _ ≤ ∑ k ∈ range (M + 1), cutMass M k *
        ((B.card : ℝ) * ((B.card : ℝ) - 1) + missing M S) :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (fixed_cut_bound pairs hS hsid hB (cutLeft k))
        (cutMass_nonneg hM k)
    _ = _ := by rw [← sum_mul, total_mass hM, one_mul]

end

end ErdosSwarm.Erdos530Gap428
