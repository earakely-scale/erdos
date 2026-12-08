import ErdosSwarm.Erdos28WeakTail
import ErdosSwarm.Erdos39FamilyPrefixes
import ErdosSwarm.Erdos955AliquotResidues
import ErdosSwarm.WeakSidonEnergy
import FormalConjecturesForMathlib.Data.Set.Density

/-!
# Positive lower density of the sumset in Erdős problem 28

If every member of a finite family has at most three ordered representations
eventually, each has a weak Sidon tail. Each positive difference occurs at most
twice in each tail. The common four-adic prefix estimate gives arbitrarily large
cutoffs where the square of the total tail count is small compared to the cutoff.
Every sum below the cutoff uses two summands below it, so the sumset of the union
has lower density zero. Applying the contrapositive to the parity classes gives
arbitrarily large even sums with at least four ordered representations.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Pointwise Topology

/-- At a common sparse cutoff for the weak Sidon tails, the interval `[0,M]`
accounts for the discarded summands of every color together. -/
private theorem exists_sparse_sumset_prefix {r : ℕ} (C : Fin r → Set ℕ) {M : ℕ}
    (hweak : ∀ i, IsWeakSidon (C i ∩ Set.Ici M)) (m : ℕ) :
    ∃ N : ℕ, m + 1 ≤ N ∧ (m + 1) * (((⋃ i, C i) + (⋃ i, C i)) ∩ Set.Iio N).ncard ≤
      (56 * r ^ 2 + 2 * (M + 1) ^ 2) * N := by
  classical
  let A := ⋃ i, C i
  let S (i : Fin r) := (Ioc M (4 ^ (m + m))).filter (· ∈ C i)
  have hS (i : Fin r) : IsWeakSidon (S i : Set ℕ) := by
    apply (hweak i).subset
    intro a ha
    obtain ⟨hI, haC⟩ := mem_filter.mp ha
    exact ⟨haC, (mem_Ioc.mp hI).1.le⟩
  obtain ⟨j, hj, hsparse⟩ :=
    Erdos39.exists_sparse_pow_four_family_prefix_of_bounded_differences S 2 m
      fun i _ hd _ => (hS i).card_filter_add_mem_le_two hd
  let N : ℕ := 4 ^ (m + j)
  let T (i : Fin r) := S i ∩ Icc 1 N
  let K := ∑ i, (T i).card
  have hT : (m + 1) * K ^ 2 ≤ 28 * r ^ 2 * N := by
    calc
      _ ≤ 4 * r ^ 2 * (3 * 2 + 1) * N := hsparse
      _ = _ := by ring
  have hmN : m + 1 ≤ N := (Nat.le_add_right m j).trans_lt (Nat.lt_pow_self (by decide : 1 < 4))
  have hNmax : N ≤ 4 ^ (m + m) := Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hj m)
  let P := range (M + 1) ∪ univ.biUnion T
  have hP (a : ℕ) (ha : a ∈ A) (haN : a < N) : a ∈ P := by
    rcases le_or_gt a M with hlo | hhi
    · exact mem_union_left _ (mem_range.mpr (by omega))
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
      refine mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_inter.mpr ⟨?_, ?_⟩⟩)
      · exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hhi, haN.le.trans hNmax⟩, hi⟩
      · exact mem_Icc.mpr ⟨by omega, haN.le⟩
  have hcover : (A + A) ∩ Set.Iio N ⊆ ↑(P + P) := by
    rintro n ⟨⟨a, ha, b, hb, rfl⟩, hn⟩
    exact add_mem_add (hP a ha ((Nat.le_add_right a b).trans_lt hn))
      (hP b hb ((Nat.le_add_left b a).trans_lt hn))
  have hPcard : P.card ≤ M + 1 + K := calc
    _ ≤ (range (M + 1)).card + (univ.biUnion T).card := card_union_le _ _
    _ ≤ M + 1 + K := by simpa only [card_range] using Nat.add_le_add_left card_biUnion_le (M + 1)
  have hcount : ((A + A) ∩ Set.Iio N).ncard ≤ 2 * K ^ 2 + 2 * (M + 1) ^ 2 := calc
    _ ≤ (P + P).card := by
      simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hcover (P + P).finite_toSet
    _ ≤ P.card ^ 2 := by simpa only [sq] using card_add_le (s := P) (t := P)
    _ ≤ (M + 1 + K) ^ 2 := Nat.pow_le_pow_left hPcard 2
    _ ≤ _ := by
      zify
      nlinarith only [sq_nonneg ((M : ℤ) + 1 - K)]
  refine ⟨N, hmN, ?_⟩
  calc
    _ ≤ (m + 1) * (2 * K ^ 2 + 2 * (M + 1) ^ 2) := Nat.mul_le_mul_left _ hcount
    _ = 2 * ((m + 1) * K ^ 2) + 2 * (M + 1) ^ 2 * (m + 1) := by ring
    _ ≤ 2 * (28 * r ^ 2 * N) + 2 * (M + 1) ^ 2 * N :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hT) (Nat.mul_le_mul_left _ hmN)
    _ = (56 * r ^ 2 + 2 * (M + 1) ^ 2) * N := by ring

/-- If each color eventually has at most three ordered representations,
the sumset of their union has lower density zero. The classes may overlap. -/
theorem lowerDensity_iUnion_add_self_eq_zero_of_eventually_sumRep_le_three {r : ℕ}
    (C : Fin r → Set ℕ) (h : ∀ i, ∀ᶠ n : ℕ in atTop, sumRep (C i) n ≤ 3) :
    ((⋃ i, C i) + (⋃ i, C i)).lowerDensity = 0 := by
  let A := ⋃ i, C i
  obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_all.mpr h)
  have hweak (i : Fin r) : IsWeakSidon (C i ∩ Set.Ici M) :=
    isWeakSidon_tail_of_sumRep_le_three fun n hn => hM n hn i
  let D : ℕ := 56 * r ^ 2 + 2 * (M + 1) ^ 2
  have hlim : Tendsto (fun m : ℕ => (D : ℝ) / (m + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (D : ℝ)
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_) ((A + A).lowerDensity_nonneg)
  apply liminf_le_of_frequently_le _ (isBoundedUnder_of ⟨0, fun _ => by positivity⟩)
  rw [frequently_atTop]
  intro B
  obtain ⟨m, hBm, hmε⟩ := ((eventually_ge_atTop B).and (hlim.eventually_lt_const hε)).exists
  obtain ⟨N, hmN, hcount⟩ := exists_sparse_sumset_prefix C hweak m
  refine ⟨N, by omega, le_trans ?_ hmε.le⟩
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  apply (div_le_div_iff₀ hN (by positivity : 0 < (m : ℝ) + 1)).mpr
  rw [mul_comm _ ((m : ℝ) + 1)]
  exact_mod_cast hcount

/-- Some fixed color class has at least four ordered representations at arbitrarily
large targets whenever the sumset of the whole family has positive lower density. -/
theorem exists_frequently_four_le_sumRep_of_pos_lowerDensity_iUnion {r : ℕ}
    (C : Fin r → Set ℕ) (hA : 0 < ((⋃ i, C i) + (⋃ i, C i)).lowerDensity) :
    ∃ i, ∃ᶠ n : ℕ in atTop, 4 ≤ sumRep (C i) n := by
  by_contra h
  apply hA.ne' (lowerDensity_iUnion_add_self_eq_zero_of_eventually_sumRep_le_three C ?_)
  intro i
  exact (not_frequently.mp (not_exists.mp h i)).mono fun _ hn => by omega

/-- If all sufficiently large sums have at most three ordered representations,
the sumset has lower natural density zero. -/
theorem lowerDensity_add_self_eq_zero_of_eventually_sumRep_le_three (A : Set ℕ)
    (h : ∀ᶠ n : ℕ in atTop, sumRep A n ≤ 3) : (A + A).lowerDensity = 0 := by
  simpa only [Set.iUnion_const] using
    lowerDensity_iUnion_add_self_eq_zero_of_eventually_sumRep_le_three
      (fun _ : Fin 1 => A) (fun _ => h)

/-- A sumset of positive lower natural density has arbitrarily large sums with
at least four ordered representations. -/
theorem frequently_four_le_sumRep_of_pos_lowerDensity (A : Set ℕ)
    (hA : 0 < (A + A).lowerDensity) : ∃ᶠ n : ℕ in atTop, 4 ≤ sumRep A n := by
  by_contra h
  have hthree : ∀ᶠ n : ℕ in atTop, sumRep A n ≤ 3 :=
    (not_frequently.mp h).mono fun _ hn => by omega
  exact hA.ne' (lowerDensity_add_self_eq_zero_of_eventually_sumRep_le_three A hthree)

/-- The ordered representation limsup is at least four whenever `A + A` has
positive lower natural density. -/
theorem four_le_limsup_sumRep_of_pos_lowerDensity (A : Set ℕ) (hA : 0 < (A + A).lowerDensity) :
    4 ≤ limsup (fun n : ℕ => (sumRep A n : ℕ∞)) atTop := by
  apply le_limsup_of_frequently_le'
  exact (frequently_four_le_sumRep_of_pos_lowerDensity A hA).mono fun _ hn => by
    exact_mod_cast hn

/-- In the two parity classes of `A`, every represented sum is even, and each
ordered representation also counts toward the representation function of `A`. -/
theorem exists_parity_classes_sumRep (A : Set ℕ) :
    ∃ C : Fin 2 → Set ℕ, (⋃ i, C i) = A ∧ (∀ i n, sumRep (C i) n ≤ sumRep A n) ∧
      ∀ i n, 0 < sumRep (C i) n → Even n := by
  classical
  let C (i : Fin 2) := {a ∈ A | a % 2 = i.val}
  refine ⟨C, Set.Subset.antisymm (Set.iUnion_subset fun _ _ ha => ha.1) ?_, ?_, ?_⟩
  · intro a ha
    exact Set.mem_iUnion.mpr ⟨⟨a % 2, Nat.mod_lt _ (by decide)⟩, ha, rfl⟩
  · intro i n
    rw [sumRep_def, sumRep_def]
    apply card_le_card
    intro p hp
    simp only [mem_filter] at hp ⊢
    obtain ⟨hp, ha, hb⟩ := hp
    exact ⟨hp, ha.1, hb.1⟩
  · intro i n hn
    rw [sumRep_def] at hn
    obtain ⟨⟨a, b⟩, hab⟩ := card_pos.mp hn
    simp only [mem_filter, HasAntidiagonal.mem_antidiagonal, C, Set.mem_ofPred_eq] at hab
    obtain ⟨hsum, ⟨_, ha⟩, _, hb⟩ := hab
    exact Nat.even_iff.mpr (by omega)

/-- Partitioning the summands by parity forces four ordered representations at
arbitrarily large even targets. -/
theorem frequently_even_four_le_sumRep_of_pos_lowerDensity (A : Set ℕ)
    (hA : 0 < (A + A).lowerDensity) : ∃ᶠ n : ℕ in atTop, Even n ∧ 4 ≤ sumRep A n := by
  obtain ⟨C, hUnion, hmono, heven⟩ := exists_parity_classes_sumRep A
  obtain ⟨i, hi⟩ := exists_frequently_four_le_sumRep_of_pos_lowerDensity_iUnion C
    (by rwa [hUnion])
  exact hi.mono fun n hn => ⟨heven i n (by omega), hn.trans (hmono i n)⟩

/-- A cofinite subset of the naturals has lower density one. -/
theorem lowerDensity_eq_one_of_finite_compl {S : Set ℕ} (h : Sᶜ.Finite) : S.lowerDensity = 1 := by
  have hden : S.HasDensity 1 := by
    apply Erdos955.hasDensity_of_agree_off (B := Set.univ)
      Set.HasDensity.univ (Nat.hasDensity_zero_of_finite h)
    intro n hn
    simpa using hn
  exact hden.liminf_eq

/-- Every asymptotic basis of order two has arbitrarily large even targets
with at least four ordered representations. -/
theorem frequently_even_four_le_sumRep_of_cofinite (A : Set ℕ) (h : (A + A)ᶜ.Finite) :
    ∃ᶠ n : ℕ in atTop, Even n ∧ 4 ≤ sumRep A n := by
  exact frequently_even_four_le_sumRep_of_pos_lowerDensity A
    (by rw [lowerDensity_eq_one_of_finite_compl h]; exact zero_lt_one)

end ErdosSwarm.Erdos28
