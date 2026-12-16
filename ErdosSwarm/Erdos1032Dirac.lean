import FormalConjectures.ErdosProblems.«1032»
import ErdosSwarm.Erdos917Dirac

/-!
# Erdős Problem 1032: Dirac's 6-critical graphs with minimum degree above `n / 2`

FC `erdos_1032.variants.dirac_six`: for infinitely many `n` there is a `6`-critical graph on
`n` vertices (in the FC sense `IsKCritical`: vertex- and edge-critical) whose minimum degree
exceeds `n / 2`.

The graph is Dirac's `dirac (2k + 3)` from `ErdosSwarm.Erdos917Dirac`: two copies of the odd cycle
`C_{2k+3}` with all edges between them. That module proves it `6`-critical (`dirac_isKCritical`);
FC #1032's `IsKCritical` has the same definition as FC #917's. Every vertex has degree
`2 + (2k + 3) = 2k + 5`, while `n / 2 = 2k + 3`. We transport the graph to `Fin n`,
`n = (2k + 3) + (2k + 3)`, along `finSumFinEquiv`.
-/

open SimpleGraph Filter

namespace ErdosSwarm.Erdos1032Dirac

open ErdosSwarm.Erdos917Dirac

/-- FC #1032's `IsKCritical` is FC #917's. -/
theorem isKCritical_iff {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    Erdos1032.IsKCritical G k ↔ Erdos917.IsKCritical G k := Iff.rfl

/-- Degrees are preserved by graph isomorphisms. -/
theorem degree_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) (v : V) :
    H.degree (φ v) = G.degree v := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr
    (φ.toEquiv.subtypeEquiv fun w => (φ.apply_mem_neighborSet_iff (v := v) (w := w)).symm).symm

/-- Every vertex of Dirac's graph on two copies of `C_{2k+3}` has degree `2k + 5`. -/
theorem dirac_degree (k : ℕ) [DecidableRel (dirac (2 * k + 3)).Adj]
    (x : Fin (2 * k + 3) ⊕ Fin (2 * k + 3)) : (dirac (2 * k + 3)).degree x = 2 * k + 5 := by
  classical
  have hcyc : ∀ i : Fin (2 * k + 3),
      (∑ j, if (cycleGraph (2 * k + 3)).Adj i j then 1 else 0) = 2 := by
    intro i
    have := cycleGraph_degree_three_le (n := 2 * k) (v := i)
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter] at this
    convert this
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter,
    Fintype.sum_sum_type]
  rcases x with i | i
  · simp only [dirac_inl_inl, dirac_inl_inr, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, hcyc]
    omega
  · simp only [dirac_inr_inr, dirac_inr_inl, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, hcyc]

open scoped Classical in
/-- Erdős #1032 (Dirac [Di52]): for infinitely many `n` there is a `6`-critical graph on `n`
vertices with minimum degree greater than `n / 2`. -/
theorem dirac_six :
    ∃ᶠ n : ℕ in atTop,
      ∃ G : SimpleGraph (Fin n), Erdos1032.IsKCritical G 6 ∧ (n : ℝ) / 2 < (G.minDegree : ℝ) := by
  rw [frequently_atTop]
  intro a
  refine ⟨(2 * a + 3) + (2 * a + 3), by omega, ?_⟩
  let e : (Fin (2 * a + 3) ⊕ Fin (2 * a + 3)) ≃ Fin ((2 * a + 3) + (2 * a + 3)) := finSumFinEquiv
  let φ : dirac (2 * a + 3) ≃g (dirac (2 * a + 3)).map e.toEmbedding := Iso.map e _
  refine ⟨(dirac (2 * a + 3)).map e.toEmbedding,
    (isKCritical_iff _ _).2 (isKCritical_of_iso φ (dirac_isKCritical a)), ?_⟩
  have hdeg : 2 * a + 5 ≤ ((dirac (2 * a + 3)).map e.toEmbedding).minDegree := by
    apply le_minDegree_of_forall_le_degree
    intro w
    obtain ⟨x, rfl⟩ := φ.surjective w
    rw [degree_iso φ x, dirac_degree a x]
  have hdeg' : ((2 * a + 5 : ℕ) : ℝ) ≤ (((dirac (2 * a + 3)).map e.toEmbedding).minDegree : ℝ) := by
    exact_mod_cast hdeg
  calc ((2 * a + 3 + (2 * a + 3) : ℕ) : ℝ) / 2 < ((2 * a + 5 : ℕ) : ℝ) := by
        push_cast
        linarith
    _ ≤ _ := by convert hdeg'

end ErdosSwarm.Erdos1032Dirac
