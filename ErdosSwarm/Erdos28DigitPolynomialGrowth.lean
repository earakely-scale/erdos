import ErdosSwarm.Erdos28DigitBasisCriterion
import ErdosSwarm.Erdos28DigitSmallCounts
import ErdosSwarm.Erdos28FiniteObstruction
import ErdosSwarm.Erdos5GapDistribution

/-!
# Polynomial representation growth in radix digit families

For a radix `q ≥ 2` and digits `0 ∈ D ⊆ range q`, put `A = digitFamily q D`.
There is a positive exponent `α` such that the represented targets with at most
`n^α` ordered representations have natural density zero. If `A + A` is cofinite,
the targets with more than `n^α` representations have density one.

Below `q^k`, leading zeros identify the representation counts of the infinite
family with those of its length-`k` block. Applying the finite small-count bound
with cap `⌊(q^α)^k⌋` bounds the exceptional count by
`(q^(p*α) * (|D| + 1/2))^k` whenever `4q ≤ 2^p`.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset Filter
open scoped Pointwise Topology

/-- Every allowed number below the radix power fits in the corresponding block. -/
theorem mem_digitFamily_iff_mem_digitBlock_of_lt {q k n : ℕ} {D : Finset ℕ}
    (hq : 0 < q) (h0 : 0 ∈ D) (hn : n < q ^ k) :
    n ∈ digitFamily q D ↔ n ∈ digitBlock q D k := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    induction i with
    | zero => exact digitBlock_mono h0 (Nat.zero_le _) hi
    | succ i ih =>
      by_cases hik : i + 1 ≤ k
      · exact digitBlock_mono h0 hik hi
      obtain ⟨d, _, a, ha, heq⟩ := mem_digitBlock_succ_iff.mp hi
      have hpow : q ^ k ≤ q ^ i := Nat.pow_le_pow_right hq (by omega)
      have hd : d = 0 := by
        by_contra hne
        have := Nat.le_mul_of_pos_left (q ^ i) (Nat.pos_of_ne_zero hne)
        omega
      simp only [hd, Nat.zero_mul, Nat.zero_add] at heq
      exact ih (heq ▸ ha)
  · intro h
    exact Set.mem_iUnion.mpr ⟨k, h⟩

/-- Representation counts agree throughout the prefix because both summands are at most
the target. -/
theorem sumRep_digitFamily_eq_block_of_lt {q k n : ℕ} {D : Finset ℕ}
    (hq : 0 < q) (h0 : 0 ∈ D) (hn : n < q ^ k) :
    sumRep (digitFamily q D) n = sumRep (digitBlock q D k : Set ℕ) n :=
  Erdos28.sumRep_congr_Iic fun _ hx => mem_digitFamily_iff_mem_digitBlock_of_lt hq h0 (hx.trans_lt hn)

/-- A geometric upper bound for represented targets whose count is at most a real power
of the target. The cap varies with the target throughout the prefix. -/
theorem ncard_pos_sumRep_digitFamily_le_rpow {q p : ℕ} {D : Finset ℕ} {α : ℝ}
    (hq : 1 < q) (hD : D ⊆ range q) (h0 : 0 ∈ D) (hp : 4 * q ≤ 2 ^ p) (hα : 0 ≤ α)
    (k : ℕ) :
    (({n : ℕ | 0 < sumRep (digitFamily q D) n ∧
        (sumRep (digitFamily q D) n : ℝ) ≤ (n : ℝ) ^ α} ∩ Set.Iio (q ^ k)).ncard : ℝ) ≤
      ((q : ℝ) ^ ((p : ℝ) * α) * (D.card + 1 / 2 : ℝ)) ^ k := by
  let B := ⌊((q : ℝ) ^ α) ^ k⌋₊
  let E := digitSmallTargets q D k B
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hsub : {n : ℕ | 0 < sumRep (digitFamily q D) n ∧
      (sumRep (digitFamily q D) n : ℝ) ≤ (n : ℝ) ^ α} ∩ Set.Iio (q ^ k) ⊆ (E : Set ℕ) := by
    rintro n ⟨⟨hpos, hcap⟩, hn⟩
    have hlt : n < q ^ k := hn
    rw [sumRep_digitFamily_eq_block_of_lt hq0 h0 hlt] at hpos hcap
    refine mem_digitSmallTargets.mpr ⟨by omega, hpos, Nat.le_floor (hcap.trans ?_)⟩
    rw [Real.rpow_pow_comm hqR α k]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hlt.le) hα
  have hcard := (Set.ncard_le_ncard hsub (finite_toSet E)).trans_eq (Set.ncard_coe_finset E)
  have hbound : (2 : ℝ) ^ k * E.card ≤
      (B : ℝ) ^ p * (2 * (D.card : ℝ) + 1) ^ k := by
    exact_mod_cast two_pow_mul_card_digitSmallTargets_le hq0 hD hp k B
  have hbase : 2 * (D.card : ℝ) + 1 = 2 * (D.card + 1 / 2 : ℝ) := by ring
  rw [hbase, mul_pow] at hbound
  have hB : (B : ℝ) ≤ ((q : ℝ) ^ α) ^ k := Nat.floor_le (by positivity)
  calc
    _ ≤ (E.card : ℝ) := by exact_mod_cast hcard
    _ ≤ (B : ℝ) ^ p * (D.card + 1 / 2 : ℝ) ^ k :=
      le_of_mul_le_mul_left (a := (2 : ℝ) ^ k) (by simpa only [mul_left_comm, mul_comm,
        mul_assoc] using hbound) (by positivity)
    _ ≤ (((q : ℝ) ^ α) ^ k) ^ p * (D.card + 1 / 2 : ℝ) ^ k := by gcongr
    _ = _ := by
      rw [pow_right_comm ((q : ℝ) ^ α) k p, ← Real.rpow_mul_natCast hqR α p,
        mul_comm α (p : ℝ), mul_pow]

/-- Any exponent satisfying the displayed strict inequality gives a density-zero
exceptional set, including for alphabets with missing sums. -/
theorem hasDensity_zero_pos_sumRep_digitFamily_le_rpow {q p : ℕ} {D : Finset ℕ} {α : ℝ}
    (hq : 1 < q) (hD : D ⊆ range q) (h0 : 0 ∈ D) (hp : 4 * q ≤ 2 ^ p)
    (hα : 0 ≤ α) (hgap : (q : ℝ) ^ ((p : ℝ) * α) * (D.card + 1 / 2 : ℝ) < q) :
    {n : ℕ | 0 < sumRep (digitFamily q D) n ∧
      (sumRep (digitFamily q D) n : ℝ) ≤ (n : ℝ) ^ α}.HasDensity 0 := by
  let base := (q : ℝ) ^ ((p : ℝ) * α) * (D.card + 1 / 2 : ℝ)
  have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hbase : 0 ≤ base := by dsimp [base]; positivity
  refine hasDensity_zero_of_radix_bound hq (C := 1) (ρ := base / q) zero_le_one
    (div_nonneg hbase hqR.le) ((div_lt_one hqR).mpr hgap) fun k => ?_
  have hratio : (q : ℝ) * (base / q) = base := by field_simp
  rw [one_mul, hratio]
  exact ncard_pos_sumRep_digitFamily_le_rpow hq hD h0 hp hα k

/-- With every digit allowed, the family consists of all natural numbers. -/
theorem digitFamily_range_eq_univ {q : ℕ} (hq : 1 < q) : digitFamily q (range q) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro n
  have hblock : digitBlock q (range q) n = range (q ^ n) :=
    eq_of_subset_of_card_le (digitBlock_subset_range (Subset.rfl) n)
      (by simp [card_digitBlock (D := range q) (Subset.rfl)])
  exact Set.mem_iUnion.mpr ⟨n, by rw [hblock]; exact mem_range.mpr (Nat.lt_pow_self hq)⟩

/-- Every zero-containing radix family has a positive exponent for which represented
targets with at most that power of the target in ordered representations have density zero. -/
theorem exists_pos_hasDensity_zero_pos_sumRep_digitFamily_le_rpow {q : ℕ} {D : Finset ℕ}
    (hq : 1 < q) (hD : D ⊆ range q) (h0 : 0 ∈ D) :
    ∃ α : ℝ, 0 < α ∧ {n : ℕ | 0 < sumRep (digitFamily q D) n ∧
      (sumRep (digitFamily q D) n : ℝ) ≤ (n : ℝ) ^ α}.HasDensity 0 := by
  by_cases hfull : D = range q
  · subst D
    refine ⟨1, one_pos, ?_⟩
    rw [digitFamily_range_eq_univ hq]
    have hempty : {n : ℕ | 0 < sumRep Set.univ n ∧
        (sumRep Set.univ n : ℝ) ≤ (n : ℝ) ^ (1 : ℝ)} = ∅ := by
      ext n
      norm_num [sumRep_def]
    rw [hempty]
    exact Set.HasDensity.empty
  have hcard : D.card < q := by
    simpa using card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hD, hfull⟩)
  have hgap : (D.card : ℝ) + 1 / 2 < q := by
    have h := (show (D.card : ℝ) + 1 ≤ q by exact_mod_cast hcard)
    linarith
  let p := 4 * q
  have hp : 4 * q ≤ 2 ^ p := Nat.lt_two_pow_self.le
  have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hcont : Continuous (fun x : ℝ => (q : ℝ) ^ ((p : ℝ) * x) * (D.card + 1 / 2 : ℝ)) :=
    ((Real.continuous_const_rpow hqR.ne').comp (continuous_const.mul continuous_id)).mul continuous_const
  have hnear : ∀ᶠ x : ℝ in 𝓝 0, (q : ℝ) ^ ((p : ℝ) * x) * (D.card + 1 / 2 : ℝ) < q :=
    hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hgap)
  obtain ⟨α, hα, hαgap⟩ := ((frequently_gt_nhds (0 : ℝ)).and_eventually hnear).exists
  exact ⟨α, hα, hasDensity_zero_pos_sumRep_digitFamily_le_rpow hq hD h0 hp hα.le hαgap⟩

/-- A cofinite radix basis has polynomially many ordered representations on a set of
natural density one. -/
theorem exists_pos_hasDensity_one_rpow_lt_sumRep_digitFamily_of_cofinite {q : ℕ} {D : Finset ℕ}
    (hq : 1 < q) (hD : D ⊆ range q) (h0 : 0 ∈ D) (hfin : (digitFamily q D + digitFamily q D)ᶜ.Finite) :
    ∃ α : ℝ, 0 < α ∧ {n : ℕ | (n : ℝ) ^ α < (sumRep (digitFamily q D) n : ℝ)}.HasDensity 1 := by
  obtain ⟨α, hα, hs⟩ := exists_pos_hasDensity_zero_pos_sumRep_digitFamily_le_rpow hq hD h0
  have hall := digitFamily_add_self hq ((finite_compl_digitFamily_add_self_iff hq hD h0).mp hfin)
  have hpos (n : ℕ) : 0 < sumRep (digitFamily q D) n := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hn := (Erdos28.sumRep_eq_zero_iff_not_mem_add _ n).mp hz
    rw [hall] at hn
    exact hn (Set.mem_univ _)
  refine ⟨α, hα, ?_⟩
  have hdiff := Erdos5.hasDensity_diff (Set.subset_univ _) hs Set.HasDensity.univ_nat_hasDensity_one
  have heq : Set.univ \ {n : ℕ | 0 < sumRep (digitFamily q D) n ∧
      (sumRep (digitFamily q D) n : ℝ) ≤ (n : ℝ) ^ α} =
      {n : ℕ | (n : ℝ) ^ α < (sumRep (digitFamily q D) n : ℝ)} := by
    ext n
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_ofPred_eq, hpos, not_le]
  rwa [heq, sub_zero] at hdiff

end ErdosSwarm.Erdos28Windows
