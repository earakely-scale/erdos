import ErdosSwarm.Erdos530Gap96.Data
import ErdosSwarm.Erdos530Gap78.Energy
import Mathlib.Data.Nat.Dist

/-!
# The energy inequality (8) for the 24/25 plan (brief W4 of `Erdos530Gap96/PLAN.md`)

`upper-deletion-sharper/NOTES.md` §3, last paragraph. Put `y_v = R(v − 1/2)/M`. For an
independent set `S`, outsiders `B` and surviving incidences `Good ⊆ B × S` whose distances
avoid the positive differences of `S` and occur at most twice each,

`(R/m)² (∑_{a,b ∈ S} W(y_a − y_b) + ∑_{x ∈ B, a ∈ S} W(y_x − y_a))
  ≤ R + (R² W(0)/m²)(D + 2V + |S|)`.

The proof groups both double sums by the distance `d = |a − b|`:

* the diagonal of `S × S` gives `|S| W(0)`;
* a positive distance `d` occurs `2 r_S(d)` times in `S × S`, and at most
  `if 0 < r_S(d) then 0 else 2` times among the good incidences; in both cases
  `2 r_S(d) + (good count) ≤ 2 + 2·C(r_S(d), 2)`;
* the discarded incidences cost at most `D W(0)`, and `∑_d C(r_S(d), 2) ≤ V`;
* the right-endpoint sum `∑_{d ≥ 1} W(Rd/M)` is at most `M/(2R)`, because each tent of `W`
  has right-endpoint sum at most its half-integral (`Erdos530Gap78.tent_sum_le`) and the tent
  weights `1/4 + 3/4` sum to one.
-/

namespace ErdosSwarm.Erdos530Gap96

open Finset ErdosSwarm.Erdos530Gap

/- ## The kernel `W96` -/

theorem W96_neg (z : ℝ) : W96 (-z) = W96 z := by
  simp only [W96, tent, abs_neg]

theorem W96_tent_nonneg {h : ℝ} (hh : 0 < h) (z : ℝ) : 0 ≤ tent h z :=
  div_nonneg (le_max_left _ _) hh.le

theorem W96_tent_le {h : ℝ} (hh : 0 < h) (z : ℝ) : tent h z ≤ tent h 0 := by
  unfold tent
  apply div_le_div_of_nonneg_right _ hh.le
  simp only [abs_zero, zero_div, sub_zero]
  have : 0 ≤ |z| / h := div_nonneg (abs_nonneg z) hh.le
  exact max_le_max le_rfl (by linarith)

theorem W96_nonneg (z : ℝ) : 0 ≤ W96 z := by
  have h1 := W96_tent_nonneg (h := 1 / 12) (by norm_num) z
  have h2 := W96_tent_nonneg (h := 6) (by norm_num) z
  unfold W96
  linarith

theorem W96_le_zero (z : ℝ) : W96 z ≤ W96 0 := by
  have h1 := W96_tent_le (h := 1 / 12) (by norm_num) z
  have h2 := W96_tent_le (h := 6) (by norm_num) z
  unfold W96
  linarith

theorem W96_zero : W96 0 = 25 / 8 := by
  norm_num [W96, tent]

/-- The right-endpoint sum of a unit-integral tent at step `ε` is at most `1/(2ε)`. -/
theorem tent_sum_le_96 {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) (n : ℕ) :
    ∑ d ∈ Icc 1 n, tent h (ε * d) ≤ 1 / (2 * ε) := by
  have htent (d : ℕ) : tent h (ε * d) = max 0 (1 - (d : ℝ) * (ε / h)) / h := by
    have e : ε * (d : ℝ) / h = (d : ℝ) * (ε / h) := by ring
    rw [tent, abs_of_nonneg (by positivity : 0 ≤ ε * (d : ℝ)), e]
  simp_rw [htent]
  rw [← sum_div, div_le_iff₀ hh]
  calc
    _ ≤ 1 / (2 * (ε / h)) := Erdos530Gap78.tent_sum_le _ (by positivity) n
    _ = 1 / (2 * ε) * h := by field_simp

/-- `∑_{d ≥ 1} W(εd) ≤ 1/(2ε)`: the tent weights `1/4` and `3/4` sum to one. -/
theorem W96_sum_le {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∑ d ∈ Icc 1 n, W96 (ε * d) ≤ 1 / (2 * ε) := by
  have h1 := tent_sum_le_96 (h := 1 / 12) (by norm_num) hε n
  have h2 := tent_sum_le_96 (h := 6) (by norm_num) hε n
  simp only [W96, sum_add_distrib, ← sum_div, ← mul_sum]
  linarith

/-- The kernel at a difference of grid coordinates depends only on the distance. -/
theorem W96_coord (R : ℝ) (M a b : ℕ) :
    W96 (R * ((a : ℝ) - 1 / 2) / M - R * ((b : ℝ) - 1 / 2) / M) =
      W96 (R / M * (Nat.dist a b : ℕ)) := by
  rcases le_total b a with h | h
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]
    congr 1
    ring
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, ← W96_neg]
    congr 1
    ring

/- ## Counting by distance -/

theorem le_one_add_choose_two (r : ℕ) : r ≤ 1 + r.choose 2 := by
  cases r with
  | zero => simp
  | succ r =>
    rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right]
    omega

/-- The ordered pairs of `S` at a positive distance `d` number at most `2 r_S(d)`. -/
theorem card_dist_le (S : Finset ℕ) (d : ℕ) :
    ((S ×ˢ S).filter fun p => Nat.dist p.1 p.2 = d).card ≤ 2 * diffCount S d := by
  set P := (S ×ˢ S).filter fun p => p.1 = p.2 + d
  have hsub : ((S ×ˢ S).filter fun p => Nat.dist p.1 p.2 = d) ⊆ P ∪ P.image Prod.swap := by
    intro p hp
    obtain ⟨hp, hd⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    simp only [Nat.dist] at hd
    rcases le_total p.2 p.1 with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, by omega⟩)
    · refine mem_union_right _ (mem_image.mpr ⟨p.swap, ?_, Prod.swap_swap p⟩)
      have hsw : p.swap.1 = p.swap.2 + d := by
        simp only [Prod.fst_swap, Prod.snd_swap]
        omega
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hsw⟩
  calc
    _ ≤ (P ∪ P.image Prod.swap).card := card_le_card hsub
    _ ≤ P.card + (P.image Prod.swap).card := card_union_le _ _
    _ ≤ P.card + P.card := Nat.add_le_add_left card_image_le _
    _ = 2 * diffCount S d := by rw [diffCount]; ring

/-- (8) for any kernel profile `φ` on distances, with `0 ≤ φ ≤ φ 0`: the double sums are at
most twice the right-endpoint sum plus `φ 0 (D + 2V + |S|)`. -/
theorem energy_count {M : ℕ} {S B : Finset ℕ} {Good : Finset (ℕ × ℕ)} {D V : ℝ}
    (φ : ℕ → ℝ) (hφ0 : ∀ d, 0 ≤ φ d) (hφ : ∀ d, φ d ≤ φ 0)
    (hS : S ⊆ host M) (hB : B ⊆ host M) (hdisj : Disjoint B S)
    (hGood : Good ⊆ B ×ˢ S) (hbad : (((B ×ˢ S) \ Good).card : ℝ) ≤ D)
    (hpack : ∀ d, 0 < d →
      (Good.filter fun p => Nat.dist p.1 p.2 = d).card ≤ if 0 < diffCount S d then 0 else 2)
    (hV : (∑ d ∈ (range (M + 1)).filter (0 < ·), ((diffCount S d).choose 2 : ℝ)) ≤ V) :
    ∑ a ∈ S, ∑ b ∈ S, φ (Nat.dist a b) + ∑ x ∈ B, ∑ a ∈ S, φ (Nat.dist x a) ≤
      2 * ∑ d ∈ Icc 1 M, φ d + φ 0 * (D + 2 * V + S.card) := by
  set T := (range (M + 1)).filter (0 < ·) with hT
  have hTI : T = Icc 1 M := by
    ext d
    simp only [hT, mem_filter, mem_range, mem_Icc]
    omega
  have hhost : ∀ {a}, a ∈ host M → 1 ≤ a ∧ a ≤ M := fun ha => mem_Icc.mp ha
  have hφ00 := hφ0 0
  -- the seed energy
  have hseed : ∑ a ∈ S, ∑ b ∈ S, φ (Nat.dist a b) ≤
      S.card * φ 0 + ∑ d ∈ T, 2 * (diffCount S d : ℝ) * φ d := by
    rw [← sum_product' S S (fun a b => φ (Nat.dist a b)),
      ← sum_filter_add_sum_filter_not (S ×ˢ S) (fun p : ℕ × ℕ => p.1 = p.2)]
    refine add_le_add ?_ ?_
    · calc
        _ = ∑ p ∈ (S ×ˢ S).filter (fun p : ℕ × ℕ => p.1 = p.2), φ 0 :=
          sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2, Nat.dist_self]
        _ = ((S ×ˢ S).filter (fun p : ℕ × ℕ => p.1 = p.2)).card * φ 0 := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ S.card * φ 0 := by
          gcongr
          refine card_le_card_of_injOn (fun p => p.1) ?_ ?_
          · intro p hp
            exact (mem_product.mp (mem_filter.mp hp).1).1
          · intro p hp q hq hpq
            have hp2 := (mem_filter.mp hp).2
            have hq2 := (mem_filter.mp hq).2
            exact Prod.ext hpq (by rw [← hp2, ← hq2]; exact hpq)
    · have hmaps : ∀ p ∈ (S ×ˢ S).filter (fun p : ℕ × ℕ => ¬ p.1 = p.2),
          Nat.dist p.1 p.2 ∈ T := by
        intro p hp
        obtain ⟨hp, hne⟩ := mem_filter.mp hp
        obtain ⟨h1, h2⟩ := mem_product.mp hp
        have := hhost (hS h1)
        have := hhost (hS h2)
        simp only [hT, mem_filter, mem_range, Nat.dist]
        omega
      rw [← sum_fiberwise_of_maps_to' hmaps φ]
      refine sum_le_sum fun d _ => ?_
      rw [sum_const, nsmul_eq_mul]
      gcongr
      · exact hφ0 d
      · have h := card_dist_le S d
        have hsub : (((S ×ˢ S).filter fun p : ℕ × ℕ => ¬ p.1 = p.2).filter
            fun p => Nat.dist p.1 p.2 = d) ⊆ (S ×ˢ S).filter fun p => Nat.dist p.1 p.2 = d := by
          intro p hp
          simp only [mem_filter] at hp ⊢
          exact ⟨hp.1.1, hp.2⟩
        have := (card_le_card hsub).trans h
        exact_mod_cast this
  -- the incidences of the outsiders
  have hcross : ∑ x ∈ B, ∑ a ∈ S, φ (Nat.dist x a) ≤
      D * φ 0 + ∑ d ∈ T, ((Good.filter fun p => Nat.dist p.1 p.2 = d).card : ℝ) * φ d := by
    rw [← sum_product' B S (fun x a => φ (Nat.dist x a)), ← sum_sdiff hGood]
    refine add_le_add ?_ (le_of_eq ?_)
    · calc
        _ ≤ ∑ p ∈ (B ×ˢ S) \ Good, φ 0 := sum_le_sum fun p _ => hφ _
        _ = (((B ×ˢ S) \ Good).card : ℝ) * φ 0 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ D * φ 0 := by gcongr
    · have hmaps : ∀ p ∈ Good, Nat.dist p.1 p.2 ∈ T := by
        intro p hp
        obtain ⟨h1, h2⟩ := mem_product.mp (hGood hp)
        have hne : p.1 ≠ p.2 := fun h => disjoint_left.mp hdisj h1 (h ▸ h2)
        have := hhost (hB h1)
        have := hhost (hS h2)
        simp only [hT, mem_filter, mem_range, Nat.dist]
        omega
      rw [← sum_fiberwise_of_maps_to' hmaps φ]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_const, nsmul_eq_mul]
  -- each positive distance
  have hpt : ∀ d ∈ T, 2 * (diffCount S d : ℝ) * φ d +
      ((Good.filter fun p => Nat.dist p.1 p.2 = d).card : ℝ) * φ d ≤
        2 * φ d + 2 * φ 0 * ((diffCount S d).choose 2 : ℝ) := by
    intro d hd
    have hd0 : 0 < d := (mem_filter.mp hd).2
    have hnat : 2 * diffCount S d + (Good.filter fun p => Nat.dist p.1 p.2 = d).card ≤
        2 + 2 * (diffCount S d).choose 2 := by
      have h := hpack d hd0
      have hc := le_one_add_choose_two (diffCount S d)
      split_ifs at h <;> omega
    have hnat' : 2 * (diffCount S d : ℝ) +
        ((Good.filter fun p => Nat.dist p.1 p.2 = d).card : ℝ) ≤
          2 + 2 * ((diffCount S d).choose 2 : ℝ) := by exact_mod_cast hnat
    have hc0 : (0 : ℝ) ≤ ((diffCount S d).choose 2 : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg (sub_nonneg.mpr hnat') (hφ0 d),
      mul_nonneg hc0 (sub_nonneg.mpr (hφ d))]
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  have hVφ := mul_le_mul_of_nonneg_left hV hφ00
  rw [hTI] at hsum hVφ
  rw [hTI] at hseed hcross
  nlinarith

/-- **W4** (`Plan.lean`, the statement unchanged). The energy inequality (8) of
`upper-deletion-sharper/NOTES.md` §3 for the discarded incidences of W3. -/
theorem energy_inequality {M : ℕ} {S B : Finset ℕ} {Good : Finset (ℕ × ℕ)} {R D V : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hS : S ⊆ host M) (hB : B ⊆ host M) (hdisj : Disjoint B S)
    (hGood : Good ⊆ B ×ˢ S) (hbad : (((B ×ˢ S) \ Good).card : ℝ) ≤ D)
    (hpack : ∀ d, 0 < d →
      (Good.filter fun p => Nat.dist p.1 p.2 = d).card ≤ if 0 < diffCount S d then 0 else 2)
    (hV : (∑ d ∈ (range (M + 1)).filter (0 < ·), ((diffCount S d).choose 2 : ℝ)) ≤ V) :
    let m := Real.sqrt M
    let y : ℕ → ℝ := fun v => R * ((v : ℝ) - 1 / 2) / M
    (R / m) ^ 2 * ∑ a ∈ S, ∑ b ∈ S, W96 (y a - y b) +
        (R / m) ^ 2 * ∑ x ∈ B, ∑ a ∈ S, W96 (y x - y a) ≤
      R + R ^ 2 * W96 0 / m ^ 2 * (D + 2 * V + S.card) := by
  intro m y
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hm2 : m ^ 2 = M := Real.sq_sqrt hM'.le
  set φ : ℕ → ℝ := fun d => W96 (R / M * (d : ℝ)) with hφdef
  have hy : ∀ a b : ℕ, W96 (y a - y b) = φ (Nat.dist a b) := fun a b => W96_coord R M a b
  simp_rw [hy]
  have hφ0 : φ 0 = W96 0 := by simp [hφdef]
  have hcount := energy_count φ (fun d => W96_nonneg _) (fun d => by rw [hφ0]; exact W96_le_zero _)
    hS hB hdisj hGood hbad hpack hV
  have hrs : ∑ d ∈ Icc 1 M, φ d ≤ M / (2 * R) := by
    have := W96_sum_le (ε := R / M) (by positivity) M
    calc
      _ ≤ 1 / (2 * (R / M)) := this
      _ = M / (2 * R) := by field_simp
  rw [hφ0] at hcount
  have key : ∑ a ∈ S, ∑ b ∈ S, φ (Nat.dist a b) + ∑ x ∈ B, ∑ a ∈ S, φ (Nat.dist x a) ≤
      M / R + W96 0 * (D + 2 * V + S.card) := by
    have e : 2 * ((M : ℝ) / (2 * R)) = M / R := by field_simp
    linarith
  rw [div_pow, hm2, ← mul_add]
  calc
    R ^ 2 / M * (∑ a ∈ S, ∑ b ∈ S, φ (Nat.dist a b) + ∑ x ∈ B, ∑ a ∈ S, φ (Nat.dist x a)) ≤
        R ^ 2 / M * (M / R + W96 0 * (D + 2 * V + S.card)) := by gcongr
    _ = R + R ^ 2 * W96 0 / M * (D + 2 * V + S.card) := by
      field_simp
