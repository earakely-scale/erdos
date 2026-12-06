import ErdosSwarm.Erdos69ResidueCount
import ErdosSwarm.Erdos955PeriodicOddAbundant

/-!
# Upper density of odd abundant numbers and periodic aliquot inputs

On odd inputs, the aliquot ratio is the sum of reciprocals of odd divisors
greater than one. An odd multiple of `d` lies in the class `d` modulo `2*d`.
We use this count for divisors through 31. For larger odd divisors, counting
all positive multiples gives a reciprocal-square tail of at most `1/64`.
The resulting first moment bounds the count of odd abundant inputs below
`X` by `X/8 + 2`. The periodic-point reduction transfers its upper-density
bound to the union of all aliquot cycles. Whether that union has density zero
and the original Erdős #955 preimage conjecture both remain open.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)
open scoped Topology Classical

private def oddDivisor (j : ℕ) : ℕ := 2 * j + 3

private theorem aliquotRatio_eq_sum_oddDivisors {n K : ℕ} (hn : Odd n) (hK : n ≤ K) :
    aliquotRatio n = ∑ j ∈ range K,
      if oddDivisor j ∣ n then (oddDivisor j : ℝ)⁻¹ else 0 := by
  have hratio := aliquotRatio_sub_gcd_eq_sum 1 hn.pos
  have hone : aliquotRatio 1 = 0 := by simp [aliquotRatio, _root_.Erdos955.s_one]
  simp only [Nat.gcd_one_left, hone, sub_zero, Nat.divisors_one, sdiff_singleton_eq_erase] at hratio
  have hdiv : n.divisors.erase 1 =
      ((range K).filter fun j => oddDivisor j ∣ n).image oddDivisor := by
    ext d
    simp only [mem_erase, Nat.mem_divisors, mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨hne, hd, _⟩
      obtain ⟨k, hk⟩ := (hn.of_dvd_nat hd).exists_bit1
      have hle := (Nat.le_of_dvd hn.pos hd).trans hK
      have heq : oddDivisor (k - 1) = d := by unfold oddDivisor; omega
      exact ⟨k - 1, ⟨by omega, heq ▸ hd⟩, heq⟩
    · rintro ⟨j, ⟨_, hd⟩, rfl⟩
      exact ⟨by unfold oddDivisor; omega, hd, hn.pos.ne'⟩
  rw [hratio, hdiv, sum_image, ← sum_filter]
  intro a _ b _ hab
  unfold oddDivisor at hab
  omega

private def oddMultipleCount (X d : ℕ) : ℕ :=
  (((range X).filter Odd).filter fun n => d ∣ n).card

private theorem oddMultipleCount_le_residue (X : ℕ) {d : ℕ} (hd : 0 < d) :
    (oddMultipleCount X d : ℝ) ≤ (X : ℝ) / ((d : ℝ) * 2) + 1 := by
  have hsub : ((range X).filter Odd).filter (fun n => d ∣ n) ⊆
      (range X).filter (fun n => n ≡ d [MOD d * 2]) := by
    intro n hn
    obtain ⟨hodd, k, rfl⟩ := mem_filter.mp hn
    obtain ⟨hX, ho⟩ := mem_filter.mp hodd
    have hk : k ≡ 1 [MOD 2] := Nat.odd_iff.mp (ho.of_dvd_nat (dvd_mul_left k d))
    exact mem_filter.mpr ⟨hX, by simpa only [mul_one] using hk.mul_left' d⟩
  have hcount := (abs_le.mp (Erdos69.abs_card_filter_modEq_sub_div_le
    (p := d * 2) (M := X) (r := d) (by positivity))).2
  push_cast at hcount
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans (by linarith only [hcount])

private theorem oddMultipleCount_le_all (X d : ℕ) :
    (oddMultipleCount X d : ℝ) ≤ (X : ℝ) / d := by
  have hsub : ((range X).filter Odd).filter (fun n => d ∣ n) ⊆
      (Ioc 0 X).filter (fun n => d ∣ n) := by
    intro n hn
    obtain ⟨hodd, hd⟩ := mem_filter.mp hn
    obtain ⟨hX, ho⟩ := mem_filter.mp hodd
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨ho.pos, (mem_range.mp hX).le⟩, hd⟩
  have hcard := card_le_card hsub
  rw [Nat.Ioc_filter_dvd_card_eq_div] at hcard
  exact (Nat.cast_le.mpr hcard).trans Nat.cast_div_le

private theorem sum_aliquotRatio_odd_eq (X K : ℕ) (hK : X ≤ K) :
    ∑ n ∈ (range X).filter Odd, aliquotRatio n =
      ∑ j ∈ range K, (oddMultipleCount X (oddDivisor j) : ℝ) * (oddDivisor j : ℝ)⁻¹ := by
  calc
    _ = ∑ n ∈ (range X).filter Odd, ∑ j ∈ range K,
          if oddDivisor j ∣ n then (oddDivisor j : ℝ)⁻¹ else 0 := by
      apply sum_congr rfl
      intro n hn
      obtain ⟨hnX, ho⟩ := mem_filter.mp hn
      exact aliquotRatio_eq_sum_oddDivisors ho ((mem_range.mp hnX).le.trans hK)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      rfl

-- For d = 2k+1, its reciprocal square is at most 1/(4k) - 1/(4(k+1)).
private theorem sum_oddDivisor_tail_le (X : ℕ) :
    ∑ j ∈ range X, (oddDivisor (15 + j) : ℝ)⁻¹ ^ 2 ≤ 1 / 64 := by
  suffices h : (∑ j ∈ range X, (oddDivisor (15 + j) : ℝ)⁻¹ ^ 2) +
      1 / (4 * ((X : ℝ) + 16)) ≤ 1 / 64 by
    linarith only [h, show 0 ≤ 1 / (4 * ((X : ℝ) + 16)) by positivity]
  induction X with
  | zero => norm_num
  | succ X ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have hstep : (oddDivisor (15 + X) : ℝ)⁻¹ ^ 2 +
        1 / (4 * ((X : ℝ) + 1 + 16)) ≤ 1 / (4 * ((X : ℝ) + 16)) := by
      unfold oddDivisor
      push_cast
      field_simp
      nlinarith
    linarith only [ih, hstep]

/-- Sum of the aliquot ratios over odd naturals strictly below the cutoff. -/
theorem sum_aliquotRatio_odd_lt_le (X : ℕ) :
    ∑ n ∈ (range X).filter Odd, aliquotRatio n ≤ (X : ℝ) / 8 + 2 := by
  let w (j : ℕ) : ℝ := (oddDivisor j : ℝ)⁻¹
  let term (j : ℕ) : ℝ := (oddMultipleCount X (oddDivisor j) : ℝ) * w j
  have hsmall : ∑ j ∈ range 15, term j ≤
      (X : ℝ) * (∑ j ∈ range 15, w j ^ 2 / 2) + ∑ j ∈ range 15, w j := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have hj : 0 < oddDivisor j := by unfold oddDivisor; omega
    calc
      term j ≤ ((X : ℝ) / ((oddDivisor j : ℝ) * 2) + 1) * w j :=
        mul_le_mul_of_nonneg_right (oddMultipleCount_le_residue X hj) (by dsimp [w]; positivity)
      _ = _ := by simp only [w, div_eq_mul_inv, mul_inv_rev]; ring
  have hlarge : ∑ j ∈ range X, term (15 + j) ≤
      (X : ℝ) * ∑ j ∈ range X, w (15 + j) ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    calc
      term (15 + j) ≤ ((X : ℝ) / oddDivisor (15 + j)) * w (15 + j) :=
        mul_le_mul_of_nonneg_right (oddMultipleCount_le_all X _) (by dsimp [w]; positivity)
      _ = _ := by simp only [w, div_eq_mul_inv]; ring
  have hcoeff : (∑ j ∈ range 15, w j ^ 2 / 2) + 1 / 64 ≤ 1 / 8 := by
    norm_num [sum_range_succ, w, oddDivisor]
  have hround : ∑ j ∈ range 15, w j ≤ 2 := by
    norm_num [sum_range_succ, w, oddDivisor]
  rw [sum_aliquotRatio_odd_eq X (15 + X) (by omega)]
  change ∑ j ∈ range (15 + X), term j ≤ _
  rw [sum_range_add]
  have htail := mul_le_mul_of_nonneg_left (sum_oddDivisor_tail_le X) (Nat.cast_nonneg (α := ℝ) X)
  change (X : ℝ) * (∑ j ∈ range X, w (15 + j) ^ 2) ≤ _ at htail
  linarith only [hsmall, hlarge, htail, hround,
    mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg (α := ℝ) X)]

/-- At most `X/8 + 2` odd abundant inputs are strictly below `X`. -/
theorem card_oddAbundant_lt_le (X : ℕ) :
    (((range X).filter (· ∈ oddAbundant)).card : ℝ) ≤ (X : ℝ) / 8 + 2 := by
  let B := (range X).filter (· ∈ oddAbundant)
  calc
    (B.card : ℝ) = ∑ _ ∈ B, (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ B, aliquotRatio n := by
      apply sum_le_sum
      intro n hn
      have hab : Odd n ∧ n < s n := (mem_filter.mp hn).2
      apply (le_div_iff₀ (Nat.cast_pos.mpr hab.1.pos : (0 : ℝ) < n)).mpr
      simpa only [one_mul, Nat.cast_le] using hab.2.le
    _ ≤ ∑ n ∈ (range X).filter Odd, aliquotRatio n := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨hX, ho, _⟩ := mem_filter.mp hn
        exact mem_filter.mpr ⟨hX, ho⟩
      · intro n _ _
        unfold aliquotRatio
        positivity
    _ ≤ _ := sum_aliquotRatio_odd_lt_le X

/-- Upper natural density among all naturals of the odd strictly abundant inputs. -/
theorem upperDensity_oddAbundant_le_one_eighth : oddAbundant.upperDensity ≤ 1 / 8 := by
  have hlim : Tendsto (fun X : ℕ => 1 / 8 + 2 / (X : ℝ)) atTop (𝓝 (1 / 8 : ℝ)) := by
    simpa only [add_zero] using (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_add (1 / 8)
  unfold Set.upperDensity
  refine (limsup_le_limsup ?_ (isCoboundedUnder_le_of_le atTop (x := 0) fun X => by positivity)
    hlim.isBoundedUnder_le).trans_eq hlim.limsup_eq
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
  rw [partialDensity_eq_filter]
  calc
    _ ≤ ((X : ℝ) / 8 + 2) / X :=
      div_le_div_of_nonneg_right (card_oddAbundant_lt_le X) (Nat.cast_nonneg X)
    _ = _ := by field_simp [Nat.cast_ne_zero.mpr hX.ne']

/-- Upper natural density of all periodic aliquot inputs with arbitrary positive period. -/
theorem upperDensity_periodicPts_le_one_eighth : (Function.periodicPts s).upperDensity ≤ 1 / 8 := by
  rw [upperDensity_periodicPts_eq_inter_oddAbundant]
  exact (limsup_le_limsup (.of_forall (partialDensity_mono_nat Set.inter_subset_right))
    (isCoboundedUnder_le_of_le atTop (x := 0) fun X => by positivity)
    (isBoundedUnder_of ⟨1, oddAbundant.partialDensity_le_one Set.univ⟩)).trans
      upperDensity_oddAbundant_le_one_eighth

end ErdosSwarm.Erdos955
