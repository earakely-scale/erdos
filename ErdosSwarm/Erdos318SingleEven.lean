import FormalConjectures.ErdosProblems.«318»

/-!
# Erdős #318: one positive even element kills `P₁`

FC's `P₁ A` asks that for every nonconstant `±1`-valued `f` on `A \ {0}` some nonempty finite
`S ⊆ A \ {0}` has `∑_{n ∈ S} f n / n = 0`.

* `contain_single_even`: if `A` is infinite and `e` is its only positive even element, take
  `f = 1` at `e` and `-1` elsewhere. It is nonconstant because `A` has a positive odd element.
  A sum avoiding `e` is negative. A sum through `e` is `1/e - ∑_{n ∈ T} 1/n` with `T` a finite set
  of odd numbers. If it were `0`, then `M = e K` with `M = ∏ T` odd and `K = ∑_{n ∈ T} M/n`.
* `parts_i`: the odd numbers together with `2` have density `1/2` and exactly one positive even
  element, so they fail `P₁`.
-/

open Set Filter

namespace ErdosSwarm.Erdos318

/-- For an even `e ≠ 0` and a finite set `T` of odd numbers, `1/e ≠ ∑_{n ∈ T} 1/n`. -/
lemma one_div_ne_sum_one_div_of_odd {e : ℕ} (he : Even e) (he0 : e ≠ 0) (T : Finset ℕ)
    (hT : ∀ n ∈ T, Odd n) : (1 / e : ℝ) ≠ ∑ n ∈ T, (1 / n : ℝ) := by
  intro h
  have hT0 : ∀ n ∈ T, (n : ℝ) ≠ 0 := fun n hn => by
    have := (hT n hn).pos
    positivity
  have hsum : ∑ n ∈ T, (1 / n : ℝ) =
      ((∑ n ∈ T, ∏ m ∈ T.erase n, m : ℕ) : ℝ) / ((∏ n ∈ T, n : ℕ) : ℝ) := by
    rw [Nat.cast_sum, Nat.cast_prod, Finset.sum_div]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Nat.cast_prod, ← Finset.mul_prod_erase T (fun m : ℕ => (m : ℝ)) hn]
    have : ∏ m ∈ T.erase n, (m : ℝ) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun m hm => hT0 m (Finset.mem_of_mem_erase hm)
    field_simp [hT0 n hn]
  have hM0 : ((∏ n ∈ T, n : ℕ) : ℝ) ≠ 0 := by
    rw [Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.2 hT0
  have he0' : (e : ℝ) ≠ 0 := by exact_mod_cast he0
  rw [hsum, div_eq_div_iff he0' hM0, one_mul] at h
  have hMK : (∏ n ∈ T, n) = e * ∑ n ∈ T, ∏ m ∈ T.erase n, m := by
    rw [mul_comm]
    exact_mod_cast h
  have hodd : Odd (∏ n ∈ T, n) := Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb)
    odd_one hT
  rw [hMK] at hodd
  exact (Nat.not_even_iff_odd.2 hodd) (he.mul_right _)

/-- FC `erdos_318.variants.contain_single_even`: an infinite set with exactly one positive even
element does not have property `P₁`. -/
theorem contain_single_even {A : Set ℕ} (hA : A.Infinite)
    (hA' : {n | n ∈ A \ {0} ∧ Even n}.ncard = 1) : ¬ _root_.Erdos318.P₁ A := by
  obtain ⟨e, he⟩ := Set.ncard_eq_one.1 hA'
  have heA : e ∈ A \ {0} ∧ Even e := by
    have : e ∈ ({e} : Set ℕ) := rfl
    rw [← he] at this
    exact this
  have hodd : ∀ n ∈ A \ {0}, n ≠ e → Odd n := by
    intro n hn hne
    by_contra hno
    rw [Nat.not_odd_iff_even] at hno
    have : n ∈ ({n | n ∈ A \ {0} ∧ Even n} : Set ℕ) := ⟨hn, hno⟩
    rw [he] at this
    exact hne this
  obtain ⟨o, hoA, ho⟩ := (hA.sdiff (Set.toFinite ({0, e} : Set ℕ))).nonempty
  have ho0 : o ≠ 0 := fun h => ho (Or.inl h)
  have hoe : o ≠ e := fun h => ho (Or.inr h)
  have hoA0 : o ∈ A \ {0} := ⟨hoA, ho0⟩
  intro hP
  obtain ⟨S, hSne, hSA, hS⟩ := hP (fun n => if n = e then 1 else -1)
    (fun h => by
      have := congr_fun h ⟨o, hoA0⟩
      simp only [Function.comp_apply, hoe, if_false] at this
      norm_num at this)
    (fun h => by
      have := congr_fun h ⟨e, heA.1⟩
      simp only [Function.comp_apply, if_true] at this
      norm_num at this)
    (by
      rintro _ ⟨n, rfl⟩
      by_cases h : n = e <;> simp [h])
  have hS0 : ∀ n ∈ S, (0 : ℝ) < n := fun n hn => by
    have : n ≠ 0 := (hSA hn).2
    positivity
  by_cases heS : e ∈ S
  · rw [← Finset.add_sum_erase S _ heS] at hS
    have hrest : ∑ n ∈ S.erase e, (if n = e then (1 : ℝ) else -1) / n =
        -∑ n ∈ S.erase e, (1 / n : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [if_neg (Finset.ne_of_mem_erase hn)]
      ring
    rw [hrest, if_pos rfl] at hS
    refine one_div_ne_sum_one_div_of_odd heA.2 heA.1.2 (S.erase e) (fun n hn => ?_) (by linarith)
    exact hodd n (hSA (Finset.mem_of_mem_erase hn)) (Finset.ne_of_mem_erase hn)
  · have hneg : ∑ n ∈ S, (if n = e then (1 : ℝ) else -1) / n < 0 := by
      refine Finset.sum_neg (fun n hn => ?_) hSne
      have hne : n ≠ e := fun h => heS (h ▸ hn)
      rw [if_neg hne, neg_div]
      exact neg_neg_of_pos (one_div_pos.2 (hS0 n hn))
    exact hneg.ne hS

/-- The witness for `parts.i`: the odd numbers together with `2`. -/
def oddWithTwo : Set ℕ := {n | Odd n} ∪ {2}

lemma ncard_oddWithTwo_inter_Iio {b : ℕ} (hb : 3 ≤ b) :
    ((oddWithTwo ∩ Iio b).ncard : ℝ) = b - ({n : ℕ | Even n} ∩ Iio b).ncard + 1 := by
  have h1 : oddWithTwo ∩ Iio b = ({n : ℕ | Odd n} ∩ Iio b) ∪ {2} := by
    ext n
    simp only [oddWithTwo, mem_inter_iff, mem_union, mem_ofPred_eq, mem_singleton_iff, mem_Iio]
    constructor
    · rintro ⟨h | h, hn⟩
      · exact Or.inl ⟨h, hn⟩
      · exact Or.inr h
    · rintro (⟨h, hn⟩ | h)
      · exact ⟨Or.inl h, hn⟩
      · exact ⟨Or.inr h, by omega⟩
  have h2 : Disjoint ({n : ℕ | Odd n} ∩ Iio b) {2} := by
    rw [Set.disjoint_singleton_right]
    rintro ⟨h, -⟩
    exact (Nat.not_even_iff_odd.2 h) even_two
  have h3 : ({n : ℕ | Odd n} ∩ Iio b) ∪ ({n | Even n} ∩ Iio b) = Iio b := by
    rw [← Set.union_inter_distrib_right]
    ext n
    simp only [mem_inter_iff, mem_union, mem_ofPred_eq, mem_Iio]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨(Nat.even_or_odd n).symm, h⟩
  have h4 : Disjoint ({n : ℕ | Odd n} ∩ Iio b) ({n | Even n} ∩ Iio b) := by
    rw [Set.disjoint_left]
    rintro n ⟨h, -⟩ ⟨h', -⟩
    exact (Nat.not_even_iff_odd.2 h) h'
  have hfin : ∀ s : Set ℕ, (s ∩ Iio b).Finite := fun s => (Set.finite_Iio b).inter_of_right s
  have h5 := Set.ncard_union_eq h4 (hfin _) (hfin _)
  rw [h3, Set.ncard_Iio_nat] at h5
  rw [h1, Set.ncard_union_eq h2 (hfin _) (Set.toFinite _), Set.ncard_singleton]
  have h5' : (b : ℝ) = ({n : ℕ | Odd n} ∩ Iio b).ncard + ({n : ℕ | Even n} ∩ Iio b).ncard := by
    exact_mod_cast h5
  push_cast
  linarith

/-- The odd numbers together with `2` have natural density `1/2`. -/
theorem hasDensity_oddWithTwo : oddWithTwo.HasDensity (1 / 2) := by
  have he := Nat.hasDensity_even
  unfold Set.HasDensity Set.partialDensity at he ⊢
  simp only [Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat] at he ⊢
  have hlim : Tendsto (fun b : ℕ => 1 - ((({n : ℕ | Even n} ∩ Iio b).ncard : ℝ) / b) + 1 / b)
      atTop (nhds (1 - 1 / 2 + 0)) :=
    (tendsto_const_nhds.sub he).add tendsto_one_div_atTop_nhds_zero_nat
  rw [show (1 : ℝ) - 1 / 2 + 0 = 1 / 2 by norm_num] at hlim
  refine hlim.congr' (eventually_atTop.2 ⟨3, fun b hb => ?_⟩)
  show _ = ((oddWithTwo ∩ Iio b).ncard : ℝ) / b
  rw [ncard_oddWithTwo_inter_Iio hb]
  have hb0 : (b : ℝ) ≠ 0 := by
    have : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    exact this.ne'
  field_simp

/-- `2` is the only positive even element of `oddWithTwo`. -/
lemma even_part_oddWithTwo : {n | n ∈ oddWithTwo \ {0} ∧ Even n} = {2} := by
  ext n
  simp only [oddWithTwo, mem_ofPred_eq, Set.mem_sdiff, mem_union, mem_singleton_iff]
  constructor
  · rintro ⟨⟨h | h, -⟩, hev⟩
    · exact absurd hev (Nat.not_even_iff_odd.2 h)
    · exact h
  · rintro rfl
    exact ⟨⟨Or.inr rfl, by norm_num⟩, even_two⟩

/-- FC `erdos_318.parts.i`: some set of positive density does not have property `P₁`. -/
theorem parts_i : ∃ A : Set ℕ, A.HasPosDensity ∧ ¬ _root_.Erdos318.P₁ A := by
  refine ⟨oddWithTwo, ⟨1 / 2, by norm_num, hasDensity_oddWithTwo⟩, ?_⟩
  refine contain_single_even ?_ (by rw [even_part_oddWithTwo, Set.ncard_singleton])
  exact Nat.infinite_of_hasDensity_pos hasDensity_oddWithTwo (by norm_num)

end ErdosSwarm.Erdos318
