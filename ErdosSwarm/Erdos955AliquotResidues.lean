import ErdosSwarm.Erdos5
import ErdosSwarm.Erdos955CoprimeCofactor
import ErdosSwarm.Erdos955PrimeDivisorSieve

/-!
# Residues and prime values of the aliquot sum

For each positive modulus `m`, the sum of divisors is divisible by `m` outside a
set of natural density zero. Thus the aliquot sum `s n` agrees with `-n` modulo
`m` there, giving every set of residues its uniform density. Applied to the units
modulo a primorial, this proves Pollack's prime-target case of Erdős problem 955.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)
open scoped Topology ArithmeticFunction.sigma

/-- A two-set cover bounds the partial density at every cutoff. -/
theorem partialDensity_le_add_of_subset_union {A B E : Set ℕ} (h : A ⊆ B ∪ E) (N : ℕ) :
    A.partialDensity Set.univ N ≤ B.partialDensity Set.univ N + E.partialDensity Set.univ N := by
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Nat.cast_add, Nat.cast_le]
  calc
    _ ≤ ((B ∪ E) ∩ Set.Iio N).ncard := Set.ncard_le_ncard (Set.inter_subset_inter_left _ h)
      ((Set.finite_Iio N).inter_of_right _)
    _ ≤ _ := by
      rw [Set.union_inter_distrib_right]
      exact Set.ncard_union_le _ _

/-- Changing membership on a set of density zero preserves natural density. -/
theorem hasDensity_of_agree_off {A B E : Set ℕ} {d : ℝ} (hB : B.HasDensity d)
    (hE : E.HasDensity 0) (h : ∀ n, n ∉ E → (n ∈ A ↔ n ∈ B)) : A.HasDensity d := by
  have hAB : A ⊆ B ∪ E := fun n hn => or_iff_not_imp_right.mpr fun he => (h n he).mp hn
  have hBA : B ⊆ A ∪ E := fun n hn => or_iff_not_imp_right.mpr fun he => (h n he).mpr hn
  have hlo : Tendsto (fun N => B.partialDensity Set.univ N - E.partialDensity Set.univ N)
      atTop (𝓝 d) := by simpa using hB.sub hE
  have hhi : Tendsto (fun N => B.partialDensity Set.univ N + E.partialDensity Set.univ N)
      atTop (𝓝 d) := by simpa using hB.add hE
  exact hlo.squeeze hhi
    (fun N => sub_le_iff_le_add.mpr (partialDensity_le_add_of_subset_union hBA N))
    (partialDensity_le_add_of_subset_union hAB)

private theorem hasDensity_neg_residues {m : ℕ} (hm : 0 < m) (S : Finset (ZMod m)) :
    {n : ℕ | -(n : ZMod m) ∈ S}.HasDensity ((S.card : ℝ) / m) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have hper : Function.Periodic (fun n : ℕ => -(n : ZMod m) ∈ S) m := by
    intro n
    simp
  have hcount : Nat.count (fun n : ℕ => -(n : ZMod m) ∈ S) m = S.card := by
    rw [Nat.count_eq_card_filter_range]
    apply card_nbij' (fun n : ℕ => -(n : ZMod m)) (fun x : ZMod m => (-x).val)
    · intro n hn
      exact (mem_filter.mp hn).2
    · intro x hx
      exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), by simpa using hx⟩
    · intro n hn
      simpa only [neg_neg] using ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hn).1)
    · intro x hx
      simp
  simpa only [hcount] using ErdosSwarm.Erdos929.hasDensity_of_periodic hm hper

/-- If the modulus divides the divisor sum, the aliquot sum is the negative
of its input modulo that modulus. -/
theorem s_cast_eq_neg_of_dvd_sigma_one {m n : ℕ} (hd : m ∣ σ 1 n) :
    (s n : ZMod m) = -(n : ZMod m) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← Nat.cast_add, ← sigma_one_eq_s_add]
  exact (CharP.cast_eq_zero_iff (ZMod m) m _).mpr hd

/-- The aliquot sum visits a finite set of residue classes with its uniform density. -/
theorem hasDensity_aliquot_residues {m : ℕ} (hm : 0 < m) (S : Finset (ZMod m)) :
    {n : ℕ | (s n : ZMod m) ∈ S}.HasDensity ((S.card : ℝ) / m) := by
  apply hasDensity_of_agree_off (hasDensity_neg_residues hm S)
    (hasDensity_zero_not_dvd_sigma_one hm)
  intro n hn
  change (s n : ZMod m) ∈ S ↔ -(n : ZMod m) ∈ S
  rw [s_cast_eq_neg_of_dvd_sigma_one (not_not.mp hn)]

/-- Pollack's prime-target theorem. The units modulo a primorial have arbitrarily
small density, and the finitely many primes dividing it contribute density zero. -/
theorem hasDensity_zero_prime_aliquot : {n : ℕ | (s n).Prime}.HasDensity 0 := by
  classical
  apply tendsto_order.2
  refine ⟨fun a ha => .of_forall fun N => ha.trans_le (by positivity), ?_⟩
  intro ε hε
  obtain ⟨z, hz⟩ := ErdosSwarm.Erdos5.exists_primorial_totient_le (half_pos hε)
  let M := primorial z
  have hM : 0 < M := primorial_pos z
  let _ : NeZero M := ⟨hM.ne'⟩
  let U : Finset (ZMod M) := univ.map ⟨Units.val, Units.val_injective⟩
  have hcard : U.card = M.totient := by simp [U, ZMod.card_units_eq_totient]
  have hfrac : (U.card : ℝ) / M < ε := by
    rw [hcard]
    exact ((div_le_iff₀ (Nat.cast_pos.mpr hM)).mpr hz).trans_lt (half_lt_self hε)
  have hfinite := preimage_hasDensity_zero_of_finite M.divisors.finite_toSet
  have hunits := hasDensity_aliquot_residues hM U
  have hsub : {n : ℕ | (s n).Prime} ⊆
      {n : ℕ | (s n : ZMod M) ∈ U} ∪ {n : ℕ | s n ∈ M.divisors} := by
    intro n hp
    by_cases hd : s n ∣ M
    · exact Or.inr (Nat.mem_divisors.mpr ⟨hd, hM.ne'⟩)
    · obtain ⟨u, hu⟩ := ZMod.isUnit_prime_of_not_dvd hp hd
      exact Or.inl (mem_map.mpr ⟨u, mem_univ _, hu⟩)
  have hbound := (hunits.add hfinite).eventually_lt_const (by simpa using hfrac)
  exact hbound.mono fun N hN => (partialDensity_le_add_of_subset_union hsub N).trans_lt hN

end ErdosSwarm.Erdos955
