import ErdosSwarm.Erdos530Marginal.HPerfectMarginals
import ErdosSwarm.Erdos530Marginal.IndepTail

/-!
# Independent Sidon sets in a random subset, and a partition into `K` parts (Erdős #530 P9ey)

`sidonNum G T` is the largest size of a Sidon subset of `T` that is independent in `G`. In the
deletion argument for Erdős #530 a surviving target is such a set, so the union bound may use
`sidonNum` in place of the independence number.

* `sidon_tail`: the bounded-differences tail of `sidonNum` under random deletion;
* `exists_partition_bern`: `K` disjoint parts of `U` do at least as well as `K` independent
  random subsets of density `1/K`, since a uniformly random colouring has such subsets as classes;
* `exists_disjoint_sidon`: so if the mean of `sidonNum` at density `1/K` exceeds `a`, then `U`
  contains `K` pairwise disjoint independent Sidon sets with more than `K a` elements in total.
-/

namespace ErdosSwarm.Erdos530Marginal

open Finset MeasureTheory ErdosSwarm.Erdos530Gap
open scoped Classical

noncomputable section

/-- The largest size of a Sidon subset of `T` that is independent in `G`. -/
def sidonNum (G : SimpleGraph ℕ) (T : Finset ℕ) : ℕ :=
  (T.powerset.filter fun S : Finset ℕ =>
    IsSidon (S : Set ℕ) ∧ G.IsIndepSet (S : Set ℕ)).sup card

theorem card_le_sidonNum {G : SimpleGraph ℕ} {S T : Finset ℕ} (hST : S ⊆ T)
    (hS : IsSidon (S : Set ℕ)) (hI : G.IsIndepSet (S : Set ℕ)) : S.card ≤ sidonNum G T :=
  le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 hST, hS, hI⟩)

theorem exists_card_eq_sidonNum (G : SimpleGraph ℕ) (T : Finset ℕ) :
    ∃ S ⊆ T, IsSidon (S : Set ℕ) ∧ G.IsIndepSet (S : Set ℕ) ∧ S.card = sidonNum G T := by
  obtain ⟨S, hS, h⟩ := exists_mem_eq_sup (T.powerset.filter fun S : Finset ℕ =>
    IsSidon (S : Set ℕ) ∧ G.IsIndepSet (S : Set ℕ))
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simp [IsSidon], by simp⟩⟩ card
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hS
  exact ⟨S, mem_powerset.1 h1, h2, h3, h.symm⟩

/-- Inserting or deleting one site changes `sidonNum` by at most one. -/
theorem sidonNum_bounded_differences (G : SimpleGraph ℕ) (S : Finset ℕ) (v : ℕ) :
    |(sidonNum G (insert v S) : ℝ) - sidonNum G (S.erase v)| ≤ 1 := by
  obtain ⟨I, hI, hIs, hIi, hIc⟩ := exists_card_eq_sidonNum G (S.erase v)
  obtain ⟨J, hJ, hJs, hJi, hJc⟩ := exists_card_eq_sidonNum G (insert v S)
  have h1 := card_le_sidonNum (hI.trans ((erase_subset v S).trans (subset_insert v S))) hIs hIi
  have h2 := card_le_sidonNum (G := G) (S := J.erase v) (T := S.erase v)
    (by simpa using erase_subset_erase v hJ) (Set.IsSidon.subset hJs (by simp))
    (hJi.mono (by simp))
  have h3 := pred_card_le_card_erase (s := J) (a := v)
  rw [hIc] at h1
  rw [hJc] at h3
  rw [abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast h1)), sub_le_iff_le_add']
  exact_mod_cast (by omega : sidonNum G (insert v S) ≤ sidonNum G (S.erase v) + 1)

/-- A bound on the marginal sums of all selections bounds the mean of `sidonNum`. -/
theorem bern_sidonNum_le {G : SimpleGraph ℕ} {U : Finset ℕ} {b a : ℝ}
    (ha : ∀ sel, Selection G U sel → ∑ v ∈ U, marg U b sel v ≤ a) :
    bern U b (fun S => (sidonNum G S : ℝ)) ≤ a := by
  choose sel hsub _ hind hcard using exists_card_eq_sidonNum G
  have hsel : Selection G U sel := fun S _ => ⟨hsub S, hind S⟩
  have := ha sel hsel
  rwa [sum_marg_eq_bern_card hsel, bern_congr U b fun S _ => by rw [hcard S]] at this

/-- The tail of `sidonNum` on the live sites that survive a random deletion of the host `Ω`. -/
theorem sidon_tail {Ω U : Finset ℕ} (hU : U ⊆ Ω) (G : SimpleGraph ℕ) (p : unitInterval)
    {a t n : ℝ} (ha : bern U (1 - (p : ℝ)) (fun S => (sidonNum G S : ℝ)) ≤ a)
    (ht : 0 ≤ t) (hn : 0 < n) (hcap : (U.card : ℝ) ≤ n) :
    (deletionLaw Ω p).real {ω | a + t ≤ (sidonNum G (U \ deleted Ω ω) : ℝ)} ≤
      Real.exp (-2 * t ^ 2 / n) :=
  tail_of_bern_le hU p (fun S => (sidonNum G S : ℝ))
    (fun S _ v _ => sidonNum_bounded_differences G S v) ha ht hn hcap

/-- For functions `f 0, …, f (K - 1)` of a finite set there are pairwise disjoint `T i ⊆ U` with
`∑ f i (T i)` at least the sum of the means of the `f i` on random subsets of density `1/K`. -/
theorem exists_partition_bern {K : ℕ} (hK : 0 < K) (U : Finset ℕ) :
    ∀ f : Fin K → Finset ℕ → ℝ, ∃ T : Fin K → Finset ℕ, (∀ i, T i ⊆ U) ∧
      Pairwise (fun i j => Disjoint (T i) (T j)) ∧
      ∑ i, bern U (1 / (K : ℝ)) (f i) ≤ ∑ i, f i (T i) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  induction U using Finset.induction_on with
  | empty => exact fun f => ⟨fun _ => ∅, by simp, fun _ _ _ => by simp, by simp [bern]⟩
  | insert v U hv ih =>
    intro f
    -- `g j` is the family after giving `v` to part `j`
    let g (j i : Fin K) (S : Finset ℕ) : ℝ := if i = j then f i (insert v S) else f i S
    have hg : ∑ j, ∑ i, bern U (1 / (K : ℝ)) (g j i) =
        K * ∑ i, bern (insert v U) (1 / (K : ℝ)) (f i) := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have h1 : ∀ j, bern U (1 / (K : ℝ)) (g j i) = bern U (1 / (K : ℝ)) (f i) +
          if i = j then bern U (1 / (K : ℝ)) (fun S => f i (insert v S)) -
            bern U (1 / (K : ℝ)) (f i) else 0 := by
        intro j
        by_cases h : i = j <;> simp [g, h]
      simp only [h1, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        sum_ite_eq, mem_univ, if_true]
      rw [bern_insert hv]
      field_simp
      ring
    obtain ⟨j, -, hj⟩ : ∃ j ∈ (univ : Finset (Fin K)),
        ∑ i, bern (insert v U) (1 / (K : ℝ)) (f i) ≤ ∑ i, bern U (1 / (K : ℝ)) (g j i) := by
      refine exists_le_of_sum_le ⟨⟨0, hK⟩, mem_univ _⟩ ?_
      rw [hg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    obtain ⟨T, hT, hd, hs⟩ := ih (g j)
    have hvT : ∀ i, v ∉ T i := fun i h => hv (hT i h)
    refine ⟨fun i => if i = j then insert v (T i) else T i, fun i => ?_, fun i k hik => ?_,
      hj.trans (hs.trans_eq (sum_congr rfl fun i _ => ?_))⟩
    · dsimp only
      split_ifs
      · exact insert_subset_insert v (hT i)
      · exact (hT i).trans (subset_insert v U)
    · dsimp only
      split_ifs with h1 h2 h2
      · exact absurd (h1.trans h2.symm) hik
      · exact disjoint_insert_left.2 ⟨hvT k, hd hik⟩
      · exact disjoint_insert_right.2 ⟨hvT i, hd hik⟩
      · exact hd hik
    · by_cases h : i = j <;> simp [g, h]

/-- If the mean of `sidonNum G` on a random subset of `U` of density `1/K` exceeds `a`, then `U`
contains `K` pairwise disjoint independent Sidon sets with more than `K a` elements in total. -/
theorem exists_disjoint_sidon {K : ℕ} (hK : 0 < K) {G : SimpleGraph ℕ} {U : Finset ℕ} {a : ℝ}
    (h : a < bern U (1 / (K : ℝ)) (fun S => (sidonNum G S : ℝ))) :
    ∃ S : Fin K → Finset ℕ,
      (∀ i, S i ⊆ U ∧ IsSidon (S i : Set ℕ) ∧ G.IsIndepSet (S i : Set ℕ)) ∧
      Pairwise (fun i j => Disjoint (S i) (S j)) ∧ K * a < ∑ i, ((S i).card : ℝ) := by
  obtain ⟨T, hT, hd, hs⟩ := exists_partition_bern hK U fun _ S => (sidonNum G S : ℝ)
  choose S hS h1 h2 h3 using fun i => exists_card_eq_sidonNum G (T i)
  refine ⟨S, fun i => ⟨(hS i).trans (hT i), h1 i, h2 i⟩,
    fun i j hij => (hd hij).mono (hS i) (hS j), ?_⟩
  simp only [h3]
  refine lt_of_lt_of_le ?_ hs
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_lt_mul_of_pos_left h (by exact_mod_cast hK)

end

end ErdosSwarm.Erdos530Marginal
