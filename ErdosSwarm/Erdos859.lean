import FormalConjectures.ErdosProblems.«859»
import ErdosSwarm.Erdos929

/-!
# Erdős Problem 859: `DivisorSumSet t` has positive density

A representation `t = ∑ i ∈ s, i` with `s ⊆ divisors n` only uses divisors `i ≤ t`, and each such
`i` divides `t!`. So for `n ≥ 1`, membership of `n` only depends on `n` modulo `t!`; adding `0`
makes the set exactly periodic with period `t!`. A periodic set has density `count / period`
(`ErdosSwarm.Erdos929.hasDensity_of_periodic`), positive here as the set contains `0`, and
removing the single point `0` does not change the density.
-/

open Filter Topology _root_.Erdos859

namespace ErdosSwarm.Erdos859

lemma mem_iff_add_factorial (t n : ℕ) (hn : n ≠ 0) :
    n ∈ DivisorSumSet t ↔ n + t.factorial ∈ DivisorSumSet t := by
  have key : ∀ m m' : ℕ, m ≠ 0 → m' ≠ 0 → (∀ i, 0 < i → i ≤ t → (i ∣ m ↔ i ∣ m')) →
      m ∈ DivisorSumSet t → m' ∈ DivisorSumSet t := by
    rintro m m' hm hm' hdiv ⟨s, hs, rfl⟩
    refine ⟨s, fun i hi => ?_, rfl⟩
    have hi' := hs hi
    rw [Nat.mem_divisors] at hi' ⊢
    have hpos : 0 < i := Nat.pos_of_dvd_of_pos hi'.1 (Nat.pos_of_ne_zero hm)
    have hle : i ≤ ∑ j ∈ s, j := Finset.single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _) hi
    exact ⟨(hdiv i hpos hle).1 hi'.1, hm'⟩
  have hdiv : ∀ i, 0 < i → i ≤ t → (i ∣ n ↔ i ∣ n + t.factorial) := fun i hi hit =>
    (Nat.dvd_add_left (Nat.dvd_factorial hi hit)).symm
  exact ⟨key _ _ hn (by positivity) hdiv,
    key _ _ (by positivity) hn (fun i hi hit => (hdiv i hi hit).symm)⟩

theorem positive_density (t : ℕ) : (DivisorSumSet t).HasPosDensity := by
  classical
  set M := t.factorial with hMdef
  have hM : 0 < M := Nat.factorial_pos t
  let p : ℕ → Prop := fun n => n = 0 ∨ n ∈ DivisorSumSet t
  have hp : Function.Periodic p M := by
    intro n
    simp only [p]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [zero_add, true_or]
      refine eq_true (Or.inr ?_)
      exact ⟨({t} : Finset ℕ).filter (· ≠ 0), by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_singleton] at hi
        obtain ⟨rfl, hi0⟩ := hi
        exact Nat.mem_divisors.2 ⟨Nat.dvd_factorial (Nat.pos_of_ne_zero hi0) le_rfl,
          (Nat.factorial_pos _).ne'⟩, by
        rcases Nat.eq_zero_or_pos t with rfl | ht
        · simp [Finset.filter_singleton]
        · simp [Finset.filter_singleton, ht.ne']⟩
    · have h1 : n + M ≠ 0 := by omega
      simp only [h1, false_or, hn.ne', mem_iff_add_factorial t n hn.ne']
      try rfl
  have hc : 0 < Nat.count p M := lt_of_lt_of_le
    (by rw [Nat.count_one, if_pos (Or.inl rfl)]; norm_num) (Nat.count_monotone p hM)
  have hd := ErdosSwarm.Erdos929.hasDensity_of_periodic hM hp
  refine ⟨(Nat.count p M : ℝ) / M, by positivity, ?_⟩
  by_cases ht : t = 0
  · subst ht
    have : {n : ℕ | p n} = DivisorSumSet 0 := by
      ext n; simp [p, Erdos859.erdos_859.variants.trivial_case]
    convert hd using 1
    exact this.symm
  -- `0 ∉ DivisorSumSet t` for `t ≠ 0`, so it is `{n | p n}` minus one point.
  have h0 : (0 : ℕ) ∉ DivisorSumSet t := by
    rintro ⟨s, hs, hsum⟩
    simp only [Nat.divisors_zero, Finset.subset_empty] at hs
    subst hs; simp at hsum; exact ht hsum
  have hcard : ∀ b : ℕ, 0 < b →
      ((DivisorSumSet t ∩ Set.univ ∩ Set.Iio b).ncard : ℝ) =
        ({n : ℕ | p n} ∩ Set.univ ∩ Set.Iio b).ncard - 1 := by
    intro b hb
    have hset : {n : ℕ | p n} ∩ Set.univ ∩ Set.Iio b =
        insert 0 (DivisorSumSet t ∩ Set.univ ∩ Set.Iio b) := by
      ext n
      simp only [p, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ, and_true, Set.mem_Iio,
        Set.mem_insert_iff]
      constructor
      · rintro ⟨rfl | h, hb'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, hb'⟩
      · rintro (rfl | ⟨h, hb'⟩)
        · exact ⟨Or.inl rfl, hb⟩
        · exact ⟨Or.inr h, hb'⟩
    have hfin : (DivisorSumSet t ∩ Set.univ ∩ Set.Iio b).Finite :=
      (Set.finite_Iio b).subset Set.inter_subset_right
    rw [hset, Set.ncard_insert_of_notMem (fun h => h0 h.1.1) hfin]
    push_cast; ring
  unfold Set.HasDensity at hd ⊢
  have hinv : Tendsto (fun b : ℕ => (1 : ℝ) / ((Set.univ : Set ℕ) ∩ Set.Iio b).ncard) atTop
      (𝓝 0) := by
    refine tendsto_one_div_atTop_nhds_zero_nat.congr' ?_
    filter_upwards with b
    simp [Set.ncard_Iio_nat]
  have := hd.sub hinv
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  simp only [Set.partialDensity]
  rw [hcard b hb, sub_div]
