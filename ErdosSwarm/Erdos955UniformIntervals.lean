import ErdosSwarm.Erdos955AliquotItineraries

/-!
# Aliquot residue itineraries on translated intervals

An interval of length `L` contains full blocks of a periodic set and a
remainder of length `L % m`. This bounds the counting error independently of
the initial point. Consequently an upper Buck-null set occupies a vanishing
fraction of every sufficiently long interval. Applying this to the exceptions
to the alternating residue law gives uniformity in both the initial point of
the interval and the chosen family of itineraries.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)

/-- Number of members of `A` in the half-open interval `[u, u + L)`. -/
def intervalCount (A : Set ℕ) [DecidablePred (· ∈ A)] (u L : ℕ) : ℕ :=
  Nat.count (fun i => u + i ∈ A) L

open scoped Classical

private theorem intervalCount_add (A : Set ℕ) (u L M : ℕ) :
    intervalCount A u (L + M) = intervalCount A u L + intervalCount A (u + L) M := by
  simpa only [intervalCount, Nat.add_assoc] using Nat.count_add (fun i => u + i ∈ A) L M

private theorem intervalCount_period {A : Set ℕ} {m : ℕ} (hA : Function.Periodic (· ∈ A) m)
    (u : ℕ) : intervalCount A u m = Nat.count (· ∈ A) m := by
  have h₁ := Nat.count_add (· ∈ A) u m
  have h₂ := Nat.count_add (· ∈ A) m u
  have hshift (i : ℕ) : m + i ∈ A ↔ i ∈ A := by rw [Nat.add_comm]; exact Iff.of_eq (hA i)
  simp only [hshift, Nat.add_comm m u] at h₂
  unfold intervalCount
  omega

private theorem intervalCount_blocks {A : Set ℕ} {m : ℕ} (hA : Function.Periodic (· ∈ A) m)
    (u q r : ℕ) :
    intervalCount A u (q * m + r) = q * Nat.count (· ∈ A) m + intervalCount A u r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show (q + 1) * m + r = (q * m + r) + m by ring, intervalCount_add, ih,
      intervalCount_period hA, Nat.succ_mul]
    ring

/-- For every interval start, the absolute error in its periodic count is at
most the length left after the full periods. In particular it is zero if
`m ∣ L`. -/
theorem abs_intervalCount_sub_mul_density_le_mod {A : Set ℕ} {m : ℕ} {d : ℝ} (hm : 0 < m)
    (hA : Function.Periodic (· ∈ A) m) (hd : A.HasDensity d) (u L : ℕ) :
    |(intervalCount A u L : ℝ) - L * d| ≤ (L % m : ℕ) := by
  have hmean : (Nat.count (· ∈ A) m : ℝ) / m = d :=
    tendsto_nhds_unique (ErdosSwarm.Erdos929.hasDensity_of_periodic hm hA) hd
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hd0 : 0 ≤ d := hmean ▸ (by positivity)
  have hd1 : d ≤ 1 := by
    rw [← hmean, div_le_iff₀ hm', one_mul]
    exact_mod_cast Nat.count_le (· ∈ A)
  have hmd : (m : ℝ) * d = Nat.count (· ∈ A) m := by
    rw [mul_comm, ← hmean, div_mul_cancel₀ _ hm'.ne']
  let r := L % m
  have hlen : ((L / m : ℕ) : ℝ) * m + r = L := by exact_mod_cast Nat.div_add_mod' L m
  have hmain : (L : ℝ) * d = (L / m : ℕ) * (Nat.count (· ∈ A) m : ℝ) + r * d := by
    calc
      _ = (((L / m : ℕ) : ℝ) * m + r) * d := by rw [hlen]
      _ = _ := by rw [add_mul, mul_assoc, hmd]
  have hblocks := intervalCount_blocks hA u (L / m) r
  rw [show L / m * m + r = L from Nat.div_add_mod' L m] at hblocks
  rw [hblocks, Nat.cast_add, Nat.cast_mul, hmain, add_sub_add_left_eq_sub, abs_le]
  have hcount : (intervalCount A u r : ℝ) ≤ r := by exact_mod_cast Nat.count_le (fun i => u + i ∈ A)
  have hnonneg : (0 : ℝ) ≤ intervalCount A u r := Nat.cast_nonneg _
  exact ⟨by linarith only [hnonneg, mul_le_of_le_one_right (Nat.cast_nonneg r) hd1],
    by linarith only [hcount, mul_nonneg (Nat.cast_nonneg r) hd0]⟩

/-- For any selection of residues the count differs from `L * (#R / m)` by
at most `L % m`, independently of the interval start and the selection. -/
theorem abs_intervalCount_residues_sub_le_mod {m : ℕ} (hm : 0 < m) (R : Set (ZMod m))
    (u L : ℕ) :
    |(intervalCount {n : ℕ | (n : ZMod m) ∈ R} u L : ℝ) - L * ((R.ncard : ℝ) / m)| ≤
      (L % m : ℕ) :=
  abs_intervalCount_sub_mul_density_le_mod hm (fun n => by simp)
    (hasDensity_natCast_residues hm R) u L

private theorem intervalCount_mono {A B : Set ℕ} (h : A ⊆ B) (u L : ℕ) :
    intervalCount A u L ≤ intervalCount B u L :=
  Nat.count_mono_left fun _ _ hn => h hn

private theorem eventually_const_lt_mul (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, (m : ℝ) < δ * L := by
  obtain ⟨B, hB⟩ := exists_nat_gt ((m : ℝ) / δ)
  filter_upwards [eventually_ge_atTop B] with L hL
  rw [mul_comm, ← div_lt_iff₀ hδ]
  exact hB.trans_le (Nat.cast_le.mpr hL)

/-- An upper Buck-null set occupies fewer than `ε * L` positions in every
length-`L` interval once `L` is sufficiently large, uniformly in its start. -/
theorem HasBuckDensityZero.uniform_intervalCount {A : Set ℕ} (hA : HasBuckDensityZero A)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ u : ℕ, (intervalCount A u L : ℝ) < ε * L := by
  obtain ⟨m, P, d, hm, hP, hsub, hd, hsmall⟩ := hA (ε / 2) (half_pos hε)
  filter_upwards [eventually_const_lt_mul m (half_pos hε)] with L hL
  intro u
  have herr := (abs_le.mp (abs_intervalCount_sub_mul_density_le_mod hm hP hd u L)).2
  have hr : ((L % m : ℕ) : ℝ) ≤ m := Nat.cast_le.mpr (Nat.mod_lt _ hm).le
  have hmass := mul_le_mul_of_nonneg_left hsmall.le (Nat.cast_nonneg L)
  calc
    (intervalCount A u L : ℝ) ≤ intervalCount P u L :=
      Nat.cast_le.mpr (intervalCount_mono hsub u L)
    _ < ε * L := by linarith only [herr, hr, hmass, hL]

private theorem intervalCount_le_add {A B E : Set ℕ} (h : A ⊆ B ∪ E) (u L : ℕ) :
    intervalCount A u L ≤ intervalCount B u L + intervalCount E u L := by
  refine (intervalCount_mono h u L).trans ?_
  simp only [intervalCount, Nat.count_eq_card_filter_range, Set.mem_union, filter_or]
  exact card_union_le ..

/-- Uniform joint distribution of the first `k + 1` aliquot residues. Both
the interval start and the family of itineraries may vary with its length. -/
theorem uniform_aliquot_itineraries {m : ℕ} (hm : 0 < m) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ (u : ℕ) (F : Set (Fin (k + 1) → ZMod m)),
      |(intervalCount {n : ℕ | (fun j : Fin (k + 1) => (s^[j.val] n : ZMod m)) ∈ F}
          u L : ℝ) / L -
        ({a : ZMod m | (fun j : Fin (k + 1) => (-1) ^ j.val * a) ∈ F}.ncard : ℝ) / m| < ε := by
  let E := {n : ℕ | ∃ j ≤ k, (s^[j] n : ZMod m) ≠ (-1) ^ j * (n : ZMod m)}
  have hE : HasBuckDensityZero E := hasBuckDensityZero_aliquot_orbit_exceptions hm k
  filter_upwards [hE.uniform_intervalCount (half_pos hε),
    eventually_const_lt_mul m (half_pos hε), eventually_gt_atTop (0 : ℕ)] with L he hmL hL
  intro u F
  let R := {a : ZMod m | (fun j : Fin (k + 1) => (-1) ^ j.val * a) ∈ F}
  let B := {n : ℕ | (n : ZMod m) ∈ R}
  let A := {n : ℕ | (fun j : Fin (k + 1) => (s^[j.val] n : ZMod m)) ∈ F}
  have hagree (n : ℕ) (hn : n ∉ E) : n ∈ A ↔ n ∈ B := by
    apply Iff.of_eq
    apply congrArg (· ∈ F)
    funext j
    by_contra h
    exact hn ⟨j.val, Nat.le_of_lt_succ j.isLt, h⟩
  have hAB : A ⊆ B ∪ E := fun n ha => or_iff_not_imp_right.mpr fun hn => (hagree n hn).mp ha
  have hBA : B ⊆ A ∪ E := fun n hb => or_iff_not_imp_right.mpr fun hn => (hagree n hn).mpr hb
  have hab := (Nat.cast_le (α := ℝ)).mpr (intervalCount_le_add hAB u L)
  have hba := (Nat.cast_le (α := ℝ)).mpr (intervalCount_le_add hBA u L)
  push_cast at hab hba
  have hb : |(intervalCount B u L : ℝ) - L * ((R.ncard : ℝ) / m)| ≤ (L % m : ℕ) :=
    abs_intervalCount_residues_sub_le_mod hm R u L
  have hr : ((L % m : ℕ) : ℝ) ≤ m := Nat.cast_le.mpr (Nat.mod_lt _ hm).le
  have hpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  change |(intervalCount A u L : ℝ) / L - (R.ncard : ℝ) / m| < ε
  rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hpos, div_lt_iff₀ hpos]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hb
  constructor <;> linarith only [hlo, hhi, hab, hba, he u, hr, hmL]

end ErdosSwarm.Erdos955
