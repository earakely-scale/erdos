import ErdosSwarm.Erdos28PositiveSumsetDensity
import ErdosSwarm.Erdos28SidonPrefixes
import ErdosSwarm.Erdos329PrimeBlocks

/-!
# Upper density of the sumset of a Sidon set

For a Sidon set with upper square-root density `D`, counting the unordered
pairs of summands below `N` bounds the upper natural density of its sumset
between `D²/4` and `D²/2`. The two constants come from the cutoffs `2*N`
and `N`. The sumset has a natural density exactly when `D = 0`, in which
case that density is zero. Applying the lower bound to the Krückeberg prime-block extension
gives an infinite extension of every finite Sidon seed whose sumset has upper
density at least `1/8` and lower density zero.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter
open _root_.Erdos329 (sqrtPartialDensity sidonUpperDensity)
open scoped Pointwise Topology

-- Replacing [0,N) by [1,N] can remove 0 and add N.
private theorem dist_prefixCount_countUpTo_le_one (A : Set ℕ) (N : ℕ) :
    dist (prefixCount A N : ℝ) (A.countUpTo N : ℝ) ≤ 1 := by
  have hlo : A ∩ Set.Iio N ⊆ insert 0 (A ∩ Set.Icc 1 N) := by
    rintro n ⟨hn, hnN⟩
    exact (Nat.eq_zero_or_pos n).elim Or.inl fun hn0 => Or.inr ⟨hn, hn0, hnN.le⟩
  have hhi : A ∩ Set.Icc 1 N ⊆ insert N (A ∩ Set.Iio N) := by
    rintro n ⟨hn, _, hnN⟩
    exact hnN.eq_or_lt.elim Or.inl fun h => Or.inr ⟨hn, h⟩
  have h₁ : prefixCount A N ≤ A.countUpTo N + 1 :=
    (Set.ncard_le_ncard hlo (((Set.finite_Icc 1 N).subset Set.inter_subset_right).insert 0)).trans
      (Set.ncard_insert_le _ _)
  have h₂ : A.countUpTo N ≤ prefixCount A N + 1 :=
    (Set.ncard_le_ncard hhi (((Set.finite_Iio N).subset Set.inter_subset_right).insert N)).trans
      (Set.ncard_insert_le _ _)
  have h₁' : (prefixCount A N : ℝ) ≤ A.countUpTo N + 1 := by exact_mod_cast h₁
  have h₂' : (A.countUpTo N : ℝ) ≤ prefixCount A N + 1 := by exact_mod_cast h₂
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

-- Along any cutoffs where the square-root density tends to d, the unordered
-- pair count divided by the cutoff tends to d²/2, including the diagonal pairs.
private theorem tendsto_prefix_pairs {A : Set ℕ} {u : ℕ → ℕ} {d : ℝ}
    (hu : Tendsto u atTop atTop) (hd : Tendsto (sqrtPartialDensity A ∘ u) atTop (𝓝 d)) :
    Tendsto (fun k => ((prefixCount A (u k) + 1).choose 2 : ℝ) / u k) atTop (𝓝 (d ^ 2 / 2)) := by
  have herror : Tendsto (fun k => 1 / Real.sqrt (u k)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hu)).const_div_atTop 1
  have hprefix : Tendsto (fun k => (prefixCount A (u k) : ℝ) / Real.sqrt (u k)) atTop (𝓝 d) := by
    apply hd.congr_dist
    refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) herror
    change dist ((A.countUpTo (u k) : ℝ) / _) ((prefixCount A (u k) : ℝ) / _) ≤ _
    rw [dist_comm, Real.dist_eq, ← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (dist_prefixCount_countUpTo_le_one A _) (Real.sqrt_nonneg _)
  have hprod := (hprefix.mul (hprefix.add herror)).div_const 2
  rw [add_zero, ← sq] at hprod
  refine hprod.congr fun k => ?_
  simp only [Nat.cast_choose_two, Nat.cast_add_one, add_sub_cancel_right, ← add_div,
    div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  ring

private theorem partialDensity_eq_prefix (B : Set ℕ) (n : ℕ) :
    B.partialDensity Set.univ n = (prefixCount B n : ℝ) / n := by
  simp [Set.partialDensity, prefixCount]

/-- Counting the distinct unordered pair sums below twice each cutoff bounds
the upper natural density from below. -/
theorem sidonUpperDensity_sq_div_four_le_upperDensity_add_self {A : Set ℕ} (hA : IsSidon A) :
    sidonUpperDensity A ^ 2 / 4 ≤ (A + A).upperDensity := by
  obtain ⟨u, hd, hu⟩ := exists_seq_tendsto_limsup
    (isCoboundedUnder_le_of_le atTop (f := sqrtPartialDensity A) (x := 0)
      (fun _ => div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)))
    (isBoundedUnder_of ⟨2, Erdos329.sidon_density_le hA⟩)
  have hpairs := (tendsto_prefix_pairs hu hd).div_const 2
  have hdouble : Tendsto (fun k => 2 * u k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left (u k) (by decide : 0 < 2)) hu
  apply le_limsup_of_le (isBoundedUnder_of ⟨1, (A + A).partialDensity_le_one Set.univ⟩)
  intro b hb
  have hlim : sidonUpperDensity A ^ 2 / 2 / 2 ≤ b := by
    apply le_of_tendsto hpairs
    filter_upwards [hdouble.eventually hb] with k hk
    rw [partialDensity_eq_prefix, Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℝ), ← div_div] at hk
    exact le_trans (by gcongr; exact_mod_cast choose_le_prefixCount_add_self hA (u k)) hk
  linarith

/-- Each represented sum below a cutoff uses an unordered pair from that
prefix, bounding the upper natural density from above. -/
theorem upperDensity_add_self_le_sidonUpperDensity_sq_div_two {A : Set ℕ} (hA : IsSidon A) :
    (A + A).upperDensity ≤ sidonUpperDensity A ^ 2 / 2 := by
  let B := A + A
  obtain ⟨u, hsum, hu⟩ := exists_seq_tendsto_limsup
    (isCoboundedUnder_le_of_le atTop (f := B.partialDensity Set.univ) (x := 0)
      (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    (isBoundedUnder_of ⟨1, B.partialDensity_le_one Set.univ⟩)
  -- Keep the sumset density limit while selecting a limit for the summand counts.
  let d := limsup (sqrtPartialDensity A ∘ u) atTop
  have hnonneg (n : ℕ) : 0 ≤ sqrtPartialDensity A n :=
    div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  obtain ⟨v, hd, hv⟩ := exists_seq_tendsto_limsup
    (isCoboundedUnder_le_of_le atTop (f := sqrtPartialDensity A ∘ u) (fun k => hnonneg (u k)))
    (isBoundedUnder_of ⟨2, fun k => Erdos329.sidon_density_le hA (u k)⟩)
  have hd₀ : 0 ≤ d := ge_of_tendsto hd (.of_forall fun k => hnonneg (u (v k)))
  have hdD : d ≤ sidonUpperDensity A := hu.limsup_comp_le_limsup
    (isCoboundedUnder_le_of_le _ hnonneg) (isBoundedUnder_of ⟨2, Erdos329.sidon_density_le hA⟩)
  have hpairs := tendsto_prefix_pairs (A := A) (u := u ∘ v) (d := d) (hu.comp hv) hd
  calc
    B.upperDensity ≤ d ^ 2 / 2 := by
      apply le_of_tendsto_of_tendsto' (hsum.comp hv) hpairs
      intro k
      change B.partialDensity Set.univ (u (v k)) ≤ _
      rw [partialDensity_eq_prefix]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast prefixCount_add_self_le_choose A (u (v k))) (Nat.cast_nonneg _)
    _ ≤ _ := by gcongr

/-- A Sidon sumset has natural density exactly when the summands have upper
square-root density zero. Its natural density is then zero. -/
theorem hasDensity_add_self_iff_of_isSidon {A : Set ℕ} (hA : IsSidon A) (d : ℝ) :
    (A + A).HasDensity d ↔ d = 0 ∧ sidonUpperDensity A = 0 := by
  constructor
  · intro hd
    have hcap := (isSidon_iff_sumRep_le_two A).mp hA
    have hlower := lowerDensity_add_self_eq_zero_of_eventually_sumRep_le_three A
      (.of_forall fun n => (hcap n).trans (by decide))
    have hd₀ : d = 0 := hd.liminf_eq.symm.trans hlower
    have hupper : (A + A).upperDensity = 0 := hd.limsup_eq.trans hd₀
    refine ⟨hd₀, (sq_nonpos_iff _).mp ?_⟩
    linarith only [hupper, sidonUpperDensity_sq_div_four_le_upperDensity_add_self hA]
  · rintro ⟨rfl, hD⟩
    have hupper : (A + A).upperDensity ≤ 0 := by
      simpa [hD] using upperDensity_add_self_le_sidonUpperDensity_sq_div_two hA
    exact tendsto_of_le_liminf_of_limsup_le ((A + A).lowerDensity_nonneg _) hupper
      (isBoundedUnder_of ⟨1, (A + A).partialDensity_le_one Set.univ⟩)
      (isBoundedUnder_of ⟨0, fun _ => by positivity⟩)

/-- Every finite Sidon seed extends to an infinite Sidon set whose sumset has
upper density at least one eighth and lower density zero. Every integer has at
most two ordered representations by the extended set. -/
theorem exists_infinite_sidon_superset_one_eighth_le_sumset_upperDensity {S : Finset ℕ}
    (hS : IsSidon (S : Set ℕ)) :
    ∃ A : Set ℕ, (S : Set ℕ) ⊆ A ∧ A.Infinite ∧ IsSidon A ∧
      1 / 8 ≤ (A + A).upperDensity ∧ (A + A).lowerDensity = 0 ∧ ∀ n, sumRep A n ≤ 2 := by
  obtain ⟨A, hsub, hinf, hA, hD⟩ :=
    Erdos329.exists_infinite_sidon_superset_one_div_sqrt_two_le hS
  have hcap := (isSidon_iff_sumRep_le_two A).mp hA
  refine ⟨A, hsub, hinf, hA, ?_, lowerDensity_add_self_eq_zero_of_eventually_sumRep_le_three A
    (.of_forall fun n => (hcap n).trans (by decide)), hcap⟩
  apply le_trans _ (sidonUpperDensity_sq_div_four_le_upperDensity_add_self hA)
  have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2) hD 2
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
  linarith

end ErdosSwarm.Erdos28
