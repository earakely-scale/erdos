import ErdosSwarm.Erdos955AliquotSquares

/-!
# Multiples represented by even aliquot inputs

If `m ∣ s n`, the identity `σ 1 n = s n + n` implies that either `m ∣ n` or
`m ∤ σ 1 n`. In the first case, scaling bounds the possible cofactors of `m`.
In the second, the exceptional inputs have density zero and an even input with
`s n < X` is less than `2 * X`.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)
open scoped ArithmeticFunction.sigma Classical Topology

/-- Multiples of `m` that occur as the aliquot sum of an even natural number. -/
def evenAliquotMultiples (m : ℕ) : Set ℕ :=
  {y | m ∣ y ∧ ∃ n, Even n ∧ s n = y}

/-- Every even input is at most twice its aliquot sum, including the input zero. -/
theorem le_two_mul_s_of_even {n : ℕ} (hn : Even n) : n ≤ 2 * s n := by
  obtain ⟨k, rfl⟩ := hn
  have hk : k ≤ s (k + k) := by
    simpa only [_root_.Erdos955.s_two, mul_one, mul_two] using mul_s_le_s_mul k 2
  omega

/-- All represented multiples strictly below `X` can be enumerated at inputs `2*k`
with `k < X`. Taking the image counts each distinct output once. -/
theorem evenAliquotMultiples_lt_eq (m X : ℕ) :
    (range X).filter (· ∈ evenAliquotMultiples m) =
      ((range X).image (fun k => s (2 * k))).filter (fun y => m ∣ y ∧ y < X) := by
  ext y
  simp only [mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨hy, hm, n, hn, rfl⟩
    have hbound := le_two_mul_s_of_even hn
    obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hn
    exact ⟨⟨k, by omega, rfl⟩, hm, hy⟩
  · rintro ⟨⟨k, _, rfl⟩, hm, hy⟩
    exact ⟨hy, hm, 2 * k, even_iff_two_dvd.mpr (dvd_mul_right _ _), rfl⟩

/-- Count represented multiples below a strict cutoff by their possible cofactors
and the inputs below `2*X` where the full divisor sum is exceptional. -/
theorem card_evenAliquotMultiples_lt_le {m : ℕ} (hs : 0 < s m) (X : ℕ) :
    ((range X).filter (· ∈ evenAliquotMultiples m)).card ≤
      ⌈(X : ℝ) / s m⌉₊ + ((range (2 * X)).filter (fun n => ¬m ∣ σ 1 n)).card := by
  let cofactors := range ⌈(X : ℝ) / s m⌉₊
  let exceptional := (range (2 * X)).filter (fun n => ¬m ∣ σ 1 n)
  have hcover : (range X).filter (· ∈ evenAliquotMultiples m) ⊆
      cofactors.image (fun k => s (k * m)) ∪ exceptional.image s := by
    intro y hy
    obtain ⟨hyX, hmy, n, hn, rfl⟩ := mem_filter.mp hy
    have hs_lt : s n < X := mem_range.mp hyX
    by_cases hmn : m ∣ n
    · obtain ⟨k, rfl⟩ := hmn
      have hk : k * s m < X :=
        (mul_s_le_s_mul k m).trans_lt (by simpa only [Nat.mul_comm k m] using hs_lt)
      apply mem_union_left
      refine mem_image.mpr ⟨k, mem_range.mpr (Nat.lt_ceil.mpr ?_), by rw [mul_comm]⟩
      exact (lt_div_iff₀ (Nat.cast_pos.mpr hs)).mpr (by exact_mod_cast hk)
    · apply mem_union_right
      apply mem_image_of_mem
      have hnX := (le_two_mul_s_of_even hn).trans_lt (Nat.mul_lt_mul_of_pos_left hs_lt (by decide : 0 < 2))
      refine mem_filter.mpr ⟨mem_range.mpr hnX, ?_⟩
      rwa [sigma_one_eq_s_add, Nat.dvd_add_right hmy]
  calc
    _ ≤ _ := card_le_card hcover
    _ ≤ _ := card_union_le _ _
    _ ≤ cofactors.card + exceptional.card := Nat.add_le_add card_image_le card_image_le
    _ = _ := by simp only [cofactors, exceptional, card_range]

/-- For each positive modulus with positive aliquot sum, the upper density of its
multiples represented at even inputs is at most the reciprocal of that sum. -/
theorem upperDensity_evenAliquotMultiples_le {m : ℕ} (hm : 0 < m) (hs : 0 < s m) :
    (evenAliquotMultiples m).upperDensity ≤ 1 / (s m : ℝ) := by
  let E : Set ℕ := {n | ¬m ∣ σ 1 n}
  have hdouble : Tendsto (fun X : ℕ => 2 * X) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun X => Nat.le_mul_of_pos_left X (by decide : 0 < 2)) tendsto_id
  have hE : Tendsto (fun X : ℕ => E.partialDensity Set.univ (2 * X)) atTop (𝓝 0) :=
    (hasDensity_zero_not_dvd_sigma_one hm).comp hdouble
  -- Rounding costs at most 1/X. Dividing the exceptional count by X gives twice
  -- its partial density below 2*X.
  have hlim : Tendsto (fun X : ℕ =>
      1 / (s m : ℝ) + 1 / X + 2 * E.partialDensity Set.univ (2 * X)) atTop (𝓝 (1 / (s m : ℝ))) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat.const_add (1 / (s m : ℝ))).add (hE.const_mul 2)
  unfold Set.upperDensity
  refine (limsup_le_limsup ?_ (isCoboundedUnder_le_of_le atTop (x := 0) fun X => by positivity)
    hlim.isBoundedUnder_le).trans_eq hlim.limsup_eq
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
  have hXpos : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  have hcard := Nat.cast_le (α := ℝ).mpr (card_evenAliquotMultiples_lt_le hs X)
  rw [Nat.cast_add] at hcard
  have hceil := (Nat.ceil_lt_add_one (show 0 ≤ (X : ℝ) / s m by positivity)).le
  simp only [partialDensity_eq_filter, E, Set.mem_ofPred_eq, Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ ≤ _ := div_le_div_of_nonneg_right hcard hXpos.le
    _ ≤ ((X : ℝ) / s m + 1 + ((range (2 * X)).filter (fun n => ¬m ∣ σ 1 n)).card) / X :=
      div_le_div_of_nonneg_right (add_le_add hceil le_rfl) hXpos.le
    _ = _ := by field_simp [hXpos.ne', (Nat.cast_pos.mpr hs : (0 : ℝ) < s m).ne']

end ErdosSwarm.Erdos955
