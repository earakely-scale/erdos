import ErdosSwarm.Erdos955ResidueIntervals
import ErdosSwarm.Erdos955SubpolynomialIntervalCovers
import Mathlib.Data.Int.CardIntervalMod

/-!
# Factorial residue classes in separated layers

In the half-open interval `[B, 2B)` with `B = 2^(j²)`, keep the integers
congruent to `j` modulo `j!`. A fixed multiplicative window eventually
meets at most one layer. A singleton mask modulo any fixed divisor of `j!`
weights its interval radius by the reciprocal of that divisor. Covering a
layer by ordinary intervals of total radius at most `B/8` requires more
than `√B` intervals for every `j ≥ 4`.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)
open scoped Classical Topology

/-- Left endpoint of the layer with modulus `j!`. -/
def factorialLayerBase (j : ℕ) : ℕ := 2 ^ (j ^ 2)

/-- One residue class in the half-open interval from `Bⱼ` to `2Bⱼ`. -/
def factorialResidueLayer (j : ℕ) : Finset ℕ :=
  (Ico (factorialLayerBase j) (2 * factorialLayerBase j)).filter (· ≡ j [MOD j.factorial])

/-- Union of the factorial residue layers with positive index. -/
def factorialResidueLayers : Set ℕ := {n | ∃ j : ℕ, 0 < j ∧ n ∈ factorialResidueLayer j}

theorem mem_factorialResidueLayer {j n : ℕ} : n ∈ factorialResidueLayer j ↔
    factorialLayerBase j ≤ n ∧ n < 2 * factorialLayerBase j ∧ n ≡ j [MOD j.factorial] := by
  simp [factorialResidueLayer, and_assoc]

private theorem base_pos (j : ℕ) : 0 < factorialLayerBase j := pow_pos (by decide) _

private theorem base_mono : Monotone factorialLayerBase := fun _ _ h =>
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left h 2)

private theorem base_succ (j : ℕ) :
    factorialLayerBase (j + 1) = 2 * (2 ^ j) ^ 2 * factorialLayerBase j := by
  simp only [factorialLayerBase, show (j + 1) ^ 2 = 1 + j * 2 + j ^ 2 by ring,
    pow_add, pow_mul, pow_one]

private theorem base_growth (j : ℕ) :
    (j + 1) * factorialLayerBase j ≤ factorialLayerBase (j + 1) := by
  rw [base_succ]
  apply Nat.mul_le_mul_right
  calc
    j + 1 ≤ 2 ^ j := j.lt_two_pow_self
    _ ≤ (2 ^ j) ^ 2 := by
      simpa only [sq] using Nat.le_mul_of_pos_right (2 ^ j) (pow_pos (by decide) j)
    _ ≤ 2 * (2 ^ j) ^ 2 := Nat.le_mul_of_pos_left _ (by decide)

/-- Between successive layer bases, membership in the union equals membership in layer `j`. -/
theorem mem_factorialResidueLayers_iff {j n : ℕ} (hj : 0 < j) (hl : factorialLayerBase j ≤ n)
    (hr : n < factorialLayerBase (j + 1)) :
    n ∈ factorialResidueLayers ↔ n ∈ factorialResidueLayer j := by
  refine ⟨?_, fun hn => ⟨j, hj, hn⟩⟩
  rintro ⟨k, hk, hn⟩
  obtain ⟨hklo, hkhi, _⟩ := mem_factorialResidueLayer.mp hn
  rcases lt_trichotomy k j with h | rfl | h
  · have hsep := (Nat.mul_le_mul_right (factorialLayerBase k) (show 2 ≤ k + 1 by omega)).trans
      ((base_growth k).trans (base_mono h.succ_le))
    omega
  · exact hn
  · exact (hr.not_ge ((base_mono h.succ_le).trans hklo)).elim

/-- The factorial spacing is at most `√Bⱼ / √(2^j)`. -/
theorem two_pow_mul_factorial_sq_le_factorialLayerBase (j : ℕ) :
    2 ^ j * j.factorial ^ 2 ≤ factorialLayerBase j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have hj : j + 1 ≤ 2 ^ j := j.lt_two_pow_self
    calc
      2 ^ (j + 1) * (j + 1).factorial ^ 2 =
          (2 * (j + 1) ^ 2) * (2 ^ j * j.factorial ^ 2) := by
            rw [Nat.factorial_succ, pow_succ (2 : ℕ)]; ring
      _ ≤ (2 * (2 ^ j) ^ 2) * factorialLayerBase j :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj 2)) ih
      _ = _ := (base_succ j).symm

private theorem factorial_le_base (j : ℕ) : j.factorial ≤ factorialLayerBase j := calc
  j.factorial ≤ j.factorial ^ 2 := by
    simpa only [sq] using Nat.le_mul_of_pos_right j.factorial (Nat.factorial_pos j)
  _ ≤ 2 ^ j * j.factorial ^ 2 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
  _ ≤ _ := two_pow_mul_factorial_sq_le_factorialLayerBase j

/-- The ratio of the spacing to the square root of the layer base tends to zero. -/
theorem tendsto_factorial_div_sqrt_factorialLayerBase :
    Tendsto (fun j : ℕ => (j.factorial : ℝ) / Real.sqrt (factorialLayerBase j)) atTop (𝓝 0) := by
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  apply squeeze_zero (fun j => div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (fun j => ?_)
    ((Real.tendsto_sqrt_atTop.comp hpow).const_div_atTop 1)
  apply (div_le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (base_pos j)))
    (Real.sqrt_pos.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) j))).mpr
  rw [one_mul, mul_comm, ← Real.sqrt_sq (Nat.cast_nonneg j.factorial),
    ← Real.sqrt_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j)]
  exact Real.sqrt_le_sqrt (by exact_mod_cast two_pow_mul_factorial_sq_le_factorialLayerBase j)

/-- Every complete period within the half-open layer supplies a point. -/
theorem div_le_card_factorialResidueLayer (j : ℕ) :
    factorialLayerBase j / j.factorial ≤ (factorialResidueLayer j).card := by
  let B := factorialLayerBase j
  let Q := j.factorial
  let a := ((B : ℚ) - j) / Q
  let b := ((2 : ℚ) * B - j) / Q
  have hQ : 0 < Q := Nat.factorial_pos _
  have hQ' : 0 < (Q : ℚ) := Nat.cast_pos.mpr hQ
  have hcard : ((factorialResidueLayer j).card : ℤ) = max (⌈b⌉ - ⌈a⌉) 0 := by
    simpa [factorialResidueLayer, B, Q, a, b] using
      Nat.Ico_filter_modEq_card B (2 * B) hQ j
  have hdiff : ⌈b⌉ - ⌈a⌉ ≤ ((factorialResidueLayer j).card : ℤ) :=
    hcard ▸ le_max_left _ _
  have hlen : (B : ℚ) / Q - 1 < (factorialResidueLayer j).card := calc
    _ = b - (a + 1) := by dsimp [a, b]; ring
    _ < b - (⌈a⌉ : ℤ) := sub_lt_sub_left (Int.ceil_lt_add_one a) b
    _ ≤ (⌈b⌉ : ℚ) - (⌈a⌉ : ℤ) := sub_le_sub_right (Int.le_ceil b) _
    _ ≤ _ := by exact_mod_cast hdiff
  have hlt : (B : ℚ) < ((factorialResidueLayer j).card + 1 : ℚ) * Q :=
    (div_lt_iff₀ hQ').mp (by linarith only [hlen])
  have hn : B < ((factorialResidueLayer j).card + 1) * Q := by exact_mod_cast hlt
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hQ).mpr hn)

/-- There are arbitrarily large members in each prescribed residue class. -/
theorem frequently_mem_factorialResidueLayers_modEq {m : ℕ} (hm : 0 < m) (r : ℕ) :
    ∃ᶠ n : ℕ in atTop, n ∈ factorialResidueLayers ∧ n ≡ r [MOD m] := by
  apply frequently_atTop.mpr
  intro N
  let k := max N m + 1
  let j := r + k * m
  have hk : k ≤ j := (Nat.le_mul_of_pos_right _ hm).trans (Nat.le_add_left ..)
  have hmj : m ≤ j := (le_max_right N m).trans ((Nat.le_succ _).trans hk)
  have hN : N ≤ j := (le_max_left N m).trans ((Nat.le_succ _).trans hk)
  have hj : 0 < j := hm.trans_le hmj
  have hQ : 0 < j.factorial := Nat.factorial_pos _
  have hQB := factorial_le_base j
  obtain ⟨n, hn⟩ := card_pos.mp ((Nat.div_pos hQB hQ).trans_le (div_le_card_factorialResidueLayer j))
  obtain ⟨hl, _, hmod⟩ := mem_factorialResidueLayer.mp hn
  have hjr : j ≡ r [MOD m] := by simp [j, Nat.ModEq, Nat.add_mod]
  exact ⟨n, hN.trans ((Nat.self_le_factorial j).trans (hQB.trans hl)), ⟨j, hj, hn⟩,
    (hmod.of_dvd (Nat.dvd_factorial hm hmj)).trans hjr⟩

theorem upperBuckDensity_factorialResidueLayers : upperBuckDensity factorialResidueLayers = 1 := by
  apply le_antisymm (upperBuckDensity_le_one _) (le_of_not_gt fun h => ?_)
  obtain ⟨d, ⟨m, P, hm, hp, hAP, hd⟩, hlt⟩ := upperBuckDensity_lt_iff.mp h
  have hP : P = Set.univ := Set.eq_univ_of_forall fun r => by
    obtain ⟨n, hn, hnr⟩ := (frequently_mem_factorialResidueLayers_modEq hm r).exists
    rw [← hp.map_mod_nat r, ← (show n % m = r % m from hnr), hp.map_mod_nat n]
    exact hAP hn
  rw [hP] at hd
  exact hlt.ne (tendsto_nhds_unique hd Set.HasDensity.univ)

/-- At a sufficiently large scale all members of the window belong to one
layer, whose index can be required to exceed any fixed lower bound. -/
private theorem eventually_one_layer {D : ℕ} (hD : 0 < D) (J : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ j : ℕ, J ≤ j ∧
      ∀ n ∈ factorialResidueLayers, X < D * n → n ≤ D * X → n ∈ factorialResidueLayer j := by
  let L := max J (2 * D ^ 2)
  filter_upwards [eventually_ge_atTop (2 * D * factorialLayerBase L)] with X hX
  let relevant (j : ℕ) := factorialLayerBase j ≤ D * X ∧ X < 2 * D * factorialLayerBase j
  have meets {j n : ℕ} (hn : n ∈ factorialResidueLayer j) (hl : X < D * n) (hr : n ≤ D * X) :
      relevant j := by
    obtain ⟨hlo, hhi, _⟩ := mem_factorialResidueLayer.mp hn
    refine ⟨hlo.trans hr, hl.trans_le ?_⟩
    calc
      D * n ≤ D * (2 * factorialLayerBase j) := Nat.mul_le_mul_left _ hhi.le
      _ = _ := by ring
  have large {j : ℕ} (hj : relevant j) : L < j := by
    by_contra! h
    exact hj.2.not_ge ((Nat.mul_le_mul_left _ (base_mono h)).trans hX)
  have separated {j k : ℕ} (hjk : j < k) (hj : relevant j) (hk : relevant k) : False := by
    have hgrowth : 2 * D ^ 2 ≤ j + 1 := ((le_max_right J _).trans (large hj).le).trans (Nat.le_succ _)
    have hfar : 2 * D ^ 2 * factorialLayerBase j ≤ factorialLayerBase k :=
      (Nat.mul_le_mul_right _ hgrowth).trans ((base_growth j).trans (base_mono hjk.succ_le))
    have hnear : D * X < 2 * D ^ 2 * factorialLayerBase j := calc
      _ < D * (2 * D * factorialLayerBase j) := Nat.mul_lt_mul_of_pos_left hj.2 hD
      _ = _ := by ring
    exact hnear.not_ge (hfar.trans hk.1)
  by_cases hex : ∃ j, relevant j
  · obtain ⟨j, hj⟩ := hex
    refine ⟨j, (le_max_left J _).trans (large hj).le, ?_⟩
    rintro n ⟨k, _, hn⟩ hl hr
    have hk := meets hn hl hr
    rcases lt_trichotomy k j with h | rfl | h
    · exact (separated h hk hj).elim
    · exact hn
    · exact (separated h hj hk).elim
  · refine ⟨J, le_rfl, ?_⟩
    rintro n ⟨j, _, hn⟩ hl hr
    exact (hex ⟨j, meets hn hl hr⟩).elim

/-- Each sufficiently late layer is constant modulo the chosen modulus. One
interval with a singleton mask then covers all target points in the window. -/
theorem hasResidueIntervalCover_factorialResidueLayers :
    HasResidueIntervalCover factorialResidueLayers := by
  intro D hD δ hδ
  obtain ⟨q, hq⟩ := exists_nat_gt ((D : ℝ) / δ)
  have hDr : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have hqr : 0 < (q : ℝ) := (div_pos hDr hδ).trans hq
  have hqn := Nat.cast_pos.mp hqr
  have hDq : (D : ℝ) / q ≤ δ := (div_le_iff₀ hqr).mpr (by
    simpa only [mul_comm] using ((div_lt_iff₀ hδ).mp hq).le)
  have hsmall : (1 : ℝ) / q ≤ δ := (div_le_div_of_nonneg_right (by exact_mod_cast hD) hqr.le).trans hDq
  refine ⟨q, hqn, ?_⟩
  have hlog : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_one_layer hD q, hlog.eventually_ge_atTop 1] with X hX hlogX
  obtain ⟨j, hqj, hcover⟩ := hX
  let w := (D : ℝ) * X / 2
  let I : ResidueInterval q := ⟨w, w, {(j : ZMod q)}⟩
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hwt : I.weight = 1 / q := by simp [I, ResidueInterval.weight]
  refine ⟨{I}, ?_, ?_, ?_, ?_⟩
  · simpa only [sum_singleton, hwt] using hsmall.trans (le_mul_of_one_le_right hδ.le hlogX)
  · simpa [I] using hw
  · simp only [sum_singleton, hwt]
    calc
      1 / (q : ℝ) * I.radius = (D / (q : ℝ)) * (X / 2 : ℝ) := by dsimp [I, w]; ring
      _ ≤ δ * X := mul_le_mul hDq (by linarith only [Nat.cast_nonneg (α := ℝ) X])
        (by positivity) hδ.le
  · intro n hn hl hr
    refine ⟨I, mem_singleton_self _, ?_, ?_⟩
    · have hr' : (n : ℝ) ≤ (D : ℝ) * X := by exact_mod_cast hr
      dsimp [I, w]
      exact abs_le.mpr ⟨by linarith only [Nat.cast_nonneg (α := ℝ) n], by linarith only [hr']⟩
    · exact mem_singleton.mpr ((ZMod.natCast_eq_natCast_iff ..).mpr
        ((mem_factorialResidueLayer.mp (hcover n hn hl hr)).2.2.of_dvd (Nat.dvd_factorial hqn hqj)))

theorem hasDensity_zero_factorialResidueLayers : factorialResidueLayers.HasDensity 0 :=
  hasResidueIntervalCover_factorialResidueLayers.hasDensity_zero

theorem hasDensity_zero_preimage_factorialResidueLayers : (s ⁻¹' factorialResidueLayers).HasDensity 0 :=
  hasResidueIntervalCover_factorialResidueLayers.preimage_s

/-- A closed interval of radius `w` catches at most `1 + 2w/j!` members
of layer `j`. Summing counts each covered point at least once. -/
theorem card_factorialResidueLayer_hit_le (j : ℕ) (C : Finset (ℝ × ℝ)) (hw : ∀ I ∈ C, 0 ≤ I.2) :
    (((factorialResidueLayer j).filter fun n : ℕ => ∃ I ∈ C, |(n : ℝ) - I.1| ≤ I.2).card : ℝ) ≤
      C.card + 2 * (∑ I ∈ C, I.2) / j.factorial := by
  let f : (ℝ × ℝ) ↪ ResidueInterval j.factorial := ⟨fun I => ⟨I.1, I.2, {(j : ZMod j.factorial)}⟩,
    fun _ _ h => Prod.ext (congrArg ResidueInterval.center h) (congrArg ResidueInterval.radius h)⟩
  have hwt (I : ℝ × ℝ) : (f I).weight = 1 / j.factorial := by
    change (({(j : ZMod j.factorial)} : Finset _).card : ℝ) / j.factorial = _
    rw [card_singleton, Nat.cast_one]
  have hrad (I : ℝ × ℝ) : (f I).radius = I.2 := rfl
  have heq : (factorialResidueLayer j).filter (fun n : ℕ => ∃ I ∈ C, |(n : ℝ) - I.1| ≤ I.2) =
      (factorialResidueLayer j).filter (fun n : ℕ => ∃ I ∈ C.map f, I.Matches n) := by
    ext n
    simp only [mem_filter]
    refine and_congr_right fun hn => ⟨?_, ?_⟩
    · rintro ⟨I, hI, hh⟩
      exact ⟨f I, mem_map.mpr ⟨I, hI, rfl⟩, hh, mem_singleton.mpr
        ((ZMod.natCast_eq_natCast_iff ..).mpr (mem_factorialResidueLayer.mp hn).2.2)⟩
    · rintro ⟨J, hJ, hh, _⟩
      obtain ⟨I, hI, rfl⟩ := mem_map.mp hJ
      exact ⟨I, hI, hh⟩
  have hw' (J : ResidueInterval j.factorial) (hJ : J ∈ C.map f) : 0 ≤ J.radius := by
    obtain ⟨I, hI, rfl⟩ := mem_map.mp hJ
    exact hw I hI
  rw [heq]
  apply (card_residue_intervals_le (Nat.factorial_pos j) _ (C.map f) hw').trans_eq
  simp only [sum_map, hwt, hrad, ← mul_sum, sum_const, nsmul_eq_mul]
  have hQ : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  ring

/-- For `j ≥ 4`, every family of at most `√Bⱼ` closed intervals with total
radius at most `Bⱼ/8` misses a member of layer `j`. -/
theorem exists_missed_factorialResidueLayer {j : ℕ} (hj : 4 ≤ j) (C : Finset (ℝ × ℝ))
    (hc : (C.card : ℝ) ≤ Real.sqrt (factorialLayerBase j)) (hw : ∀ I ∈ C, 0 ≤ I.2)
    (hsum : (∑ I ∈ C, I.2) ≤ (factorialLayerBase j : ℝ) / 8) :
    ∃ n ∈ factorialResidueLayer j, ∀ I ∈ C, I.2 < |(n : ℝ) - I.1| := by
  by_contra! h
  have hall : (factorialResidueLayer j).filter (fun n : ℕ => ∃ I ∈ C, |(n : ℝ) - I.1| ≤ I.2) =
      factorialResidueLayer j := filter_eq_self.mpr h
  have hbound := card_factorialResidueLayer_hit_le j C hw
  rw [hall] at hbound
  let B := factorialLayerBase j
  let Q := j.factorial
  have hQr : 0 < (Q : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hBr : 0 < (B : ℝ) := Nat.cast_pos.mpr (base_pos _)
  have hfour : 4 * (Q : ℝ) ≤ Real.sqrt B := by
    apply Real.le_sqrt_of_sq_le
    have h16 : 16 ≤ 2 ^ j := (Nat.pow_le_pow_right (by decide : 0 < 2) hj : 2 ^ 4 ≤ 2 ^ j)
    calc
      (4 * (Q : ℝ)) ^ 2 = 16 * (Q : ℝ) ^ 2 := by ring
      _ ≤ (B : ℝ) := by exact_mod_cast
        (Nat.mul_le_mul_right (Q ^ 2) h16).trans (two_pow_mul_factorial_sq_le_factorialLayerBase j)
  have hsB : Real.sqrt B ≤ B := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast base_pos j))
  have hCQ : (C.card : ℝ) * Q ≤ (B : ℝ) / 4 := by
    have hprod := mul_le_mul hc hfour (show 0 ≤ 4 * (Q : ℝ) by positivity) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt hBr.le] at hprod
    linarith only [hprod]
  have hcount : ((factorialResidueLayer j).card : ℝ) * Q ≤ C.card * (Q : ℝ) + 2 * (∑ I ∈ C, I.2) := calc
    _ ≤ ((C.card : ℝ) + 2 * (∑ I ∈ C, I.2) / Q) * Q := mul_le_mul_of_nonneg_right hbound hQr.le
    _ = (C.card : ℝ) * Q + 2 * (∑ I ∈ C, I.2) := by field_simp
  have hlower := (Nat.div_lt_iff_lt_mul (Nat.factorial_pos j)).mp
    (Nat.lt_succ_of_le (div_le_card_factorialResidueLayer j))
  have hlen : (B : ℝ) < ((factorialResidueLayer j).card + 1 : ℝ) * Q := by exact_mod_cast hlower
  change (∑ I ∈ C, I.2) ≤ (B : ℝ) / 8 at hsum
  linarith only [hlen, hcount, hCQ, hfour, hsB, hsum, hBr]

/-- At arbitrarily large scales `X = 2^(j²)`, every family satisfying the
cardinality and radius budgets misses a target point in `(X/2, 2X]`. -/
theorem frequently_factorialResidueLayers_misses_subpolynomialCover :
    ∃ᶠ X : ℕ in atTop, ∃ j : ℕ, 0 < j ∧ X = factorialLayerBase j ∧
      ∀ C : Finset (ℝ × ℝ), (C.card : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) →
        (∀ I ∈ C, 0 ≤ I.2) → (∑ I ∈ C, I.2) ≤ (1 / 8 : ℝ) * X →
        ∃ n ∈ factorialResidueLayers, X < 2 * n ∧ n ≤ 2 * X ∧
          ∀ I ∈ C, I.2 < |(n : ℝ) - I.1| := by
  apply frequently_atTop.mpr
  intro N
  let j := max 4 N
  have hj : 4 ≤ j := le_max_left ..
  have hj0 : 0 < j := by omega
  refine ⟨factorialLayerBase j, (le_max_right 4 N).trans ((Nat.self_le_factorial j).trans
    (factorial_le_base j)), j, hj0, rfl, ?_⟩
  intro C hc hw hsum
  rw [← Real.sqrt_eq_rpow] at hc
  obtain ⟨n, hn, hmiss⟩ := exists_missed_factorialResidueLayer hj C hc hw (by linarith only [hsum])
  obtain ⟨hl, hr, _⟩ := mem_factorialResidueLayer.mp hn
  have hB := base_pos j
  exact ⟨n, ⟨j, hj0, hn⟩, by omega, hr.le, hmiss⟩

theorem not_hasSubpolynomialIntervalCover_factorialResidueLayers :
    ¬ HasSubpolynomialIntervalCover factorialResidueLayers := by
  intro h
  have he := h 2 (by decide) (1 / 2) (1 / 8) (by norm_num) (by norm_num)
  obtain ⟨X, ⟨_, _, _, hmiss⟩, C, hc, hw, hsum, hcover⟩ :=
    (frequently_factorialResidueLayers_misses_subpolynomialCover.and_eventually he).exists
  obtain ⟨n, hn, hl, hr, hfar⟩ := hmiss C hc hw hsum
  obtain ⟨I, hI, hh⟩ := hcover n hn hl hr
  exact (hfar I hI).not_ge hh

end ErdosSwarm.Erdos955
