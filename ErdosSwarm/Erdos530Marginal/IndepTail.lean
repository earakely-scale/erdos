import ErdosSwarm.Erdos530Gap78.Assembly
import ErdosSwarm.Erdos530Marginal.BoundedDifferences
import ErdosSwarm.Erdos530Marginal.GraphMean

/-!
# The independence number after random deletion in one leaf

In the squared-marginal plan for Erdős #530, the window estimate bounds the sum of the
inclusion probabilities for every independent selection on the live sites `U`. For a
selection of maximum cardinality this sum is the mean independence number. Adding one
site changes the independence number by at most one, so `bounded_differences` gives a
tail bound. The probability is under deletion on the full host `Ω`, and the exponent may
use a common positive upper bound on the number of live sites across all leaves.

This proves the single-leaf step of “Explicit finite rows” in
`experiments/erdos530/upper-push/NOTES.md`. The transfer from the deletion law uses
`Erdos530Gap78.prob_retained_eq` for each possible retained subset.
-/

namespace ErdosSwarm.Erdos530Marginal

open Finset MeasureTheory ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap78 (card_le_indepNum_induce exists_indep_card_eq prob_retained_eq)
open scoped Classical

noncomputable section

/-- The sum of the inclusion probabilities is the expected size of the selection. -/
theorem sum_marg_eq_bern_card {G : SimpleGraph ℕ} {U : Finset ℕ}
    {sel : Finset ℕ → Finset ℕ} (hsel : Selection G U sel) (b : ℝ) :
    ∑ v ∈ U, marg U b sel v = bern U b (fun S => ((sel S).card : ℝ)) := by
  unfold marg
  rw [← bern_sum]
  refine bern_congr U b fun S hS => ?_
  rw [← sum_subset ((hsel S hS).1.trans hS) fun v _ hv => if_neg hv]
  simp

/-- A single selection takes a maximum independent set on each retained subset. Its
marginal sum therefore equals the mean of the usual induced-graph independence number. -/
theorem exists_selection_indep_mean (G : SimpleGraph ℕ) (U : Finset ℕ) (b : ℝ) :
    ∃ sel : Finset ℕ → Finset ℕ, Selection G U sel ∧
      (∀ S, (sel S).card = (G.induce (S : Set ℕ)).indepNum) ∧
      ∑ v ∈ U, marg U b sel v = bern U b (fun S => ((G.induce (S : Set ℕ)).indepNum : ℝ)) := by
  choose sel hsub hind hcard using exists_indep_card_eq G
  have hsel : Selection G U sel := fun S _ => ⟨hsub S, hind S⟩
  refine ⟨sel, hsel, hcard, (sum_marg_eq_bern_card hsel b).trans ?_⟩
  exact bern_congr U b fun S _ => by rw [hcard S]

/-- Unit vertex weights recover the independence number on the induced graph. -/
theorem indepNum_induce_eq_alphaW_one (G : SimpleGraph ℕ) (S : Finset ℕ) :
    (G.induce (S : Set ℕ)).indepNum = alphaW G (fun _ => 1) S := by
  apply le_antisymm
  · obtain ⟨J, hJ, hind, hcard⟩ := exists_indep_card_eq G S
    simpa [← hcard] using le_alphaW G (fun _ => 1) hJ hind
  · unfold alphaW
    refine Finset.sup_le fun J hJ => ?_
    obtain ⟨hJS, hind⟩ := mem_filter.mp hJ
    simpa using card_le_indepNum_induce (mem_powerset.mp hJS) hind

/-- Inserting or deleting one site changes the independence number by at most one. -/
theorem indepNum_induce_bounded_differences (G : SimpleGraph ℕ) (S : Finset ℕ) (v : ℕ) :
    |((G.induce (↑(insert v S) : Set ℕ)).indepNum : ℝ) -
      (G.induce (↑(S.erase v) : Set ℕ)).indepNum| ≤ 1 := by
  simp only [indepNum_induce_eq_alphaW_one]
  have hlo := alphaW_mono_set G (fun _ => 1) ((erase_subset v S).trans (subset_insert v S))
  have hhi := alphaW_le_erase G (fun _ => 1) (insert v S) v
  rw [erase_insert_eq_erase] at hhi
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hlo)), sub_le_iff_le_add']
  exact_mod_cast hhi

/-- Under deletion on `Ω`, the probability of any event on the retained sites of `U ⊆ Ω`
is its Bernoulli sum at retention `1 − p`. This includes degenerate deletion probabilities. -/
theorem prob_retained_event_eq_bern {Ω U : Finset ℕ} (hU : U ⊆ Ω) (p : unitInterval)
    (E : Finset ℕ → Prop) [DecidablePred E] :
    (deletionLaw Ω p).real {ω | E (U \ deleted Ω ω)} =
      bern U (1 - (p : ℝ)) (fun S => if E S then 1 else 0) := by
  let retained (ω : Mask Ω) := U \ deleted Ω ω
  let F := U.powerset.filter E
  have hevent : {ω | E (U \ deleted Ω ω)} = retained ⁻¹' (F : Set (Finset ℕ)) := by
    ext ω
    simp [retained, F, sdiff_subset]
  rw [hevent, ← sum_measureReal_preimage_singleton F
    (fun _ _ => (Set.to_countable _).measurableSet)]
  calc
    _ = ∑ S ∈ F, (1 - (p : ℝ)) ^ S.card * (p : ℝ) ^ (U.card - S.card) := by
      refine sum_congr rfl fun S hS => ?_
      exact prob_retained_eq hU (mem_powerset.mp (mem_filter.mp hS).1) p
    _ = _ := by simp [F, bern, sum_filter, mul_ite]

/-- If a function `f` of the retained sites has mean at most `a` and changes by at most one when a
site is inserted or deleted, then it reaches `a + t` with probability at most `exp (−2t² / n)` for
`t ≥ 0` and any positive site cap `n ≥ |U|`. The masks are drawn on the ambient host `Ω`. -/
theorem tail_of_bern_le {Ω U : Finset ℕ} (hU : U ⊆ Ω) (p : unitInterval) (f : Finset ℕ → ℝ)
    (hf : ∀ S ⊆ U, ∀ v ∈ U, |f (insert v S) - f (S.erase v)| ≤ 1) {a t n : ℝ}
    (hmean : bern U (1 - (p : ℝ)) f ≤ a) (ht : 0 ≤ t) (hn : 0 < n) (hcap : (U.card : ℝ) ≤ n) :
    (deletionLaw Ω p).real {ω | a + t ≤ f (U \ deleted Ω ω)} ≤ Real.exp (-2 * t ^ 2 / n) := by
  let b := 1 - (p : ℝ)
  have hb0 : 0 ≤ b := sub_nonneg.mpr p.2.2
  have hb1 : b ≤ 1 := sub_le_self _ p.2.1
  calc
    _ = bern U b (fun S => if a + t ≤ f S then 1 else 0) :=
      prob_retained_event_eq_bern hU p (fun S => a + t ≤ f S)
    _ ≤ bern U b (fun S => if bern U b f + t ≤ f S then 1 else 0) := by
      apply bern_mono U hb0 hb1
      intro S _
      split_ifs <;> linarith
    _ ≤ _ := by
      rcases U.eq_empty_or_nonempty with rfl | hne
      · by_cases ht0 : t = 0
        · simp [ht0, bern]
        · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
          have hfalse := not_le_of_gt (lt_add_of_pos_right (f ∅) htpos)
          simp [bern, hfalse, Real.exp_nonneg]
      · have hpos : 0 < (U.card : ℝ) := by exact_mod_cast hne.card_pos
        refine (bounded_differences U f hf hb0 hb1 ht).trans (Real.exp_le_exp.mpr ?_)
        rw [div_le_div_iff₀ hpos hn]
        nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hcap)]

/-- If every independent selection has marginal sum at most `a`, then the live independence
number reaches `a + t` with probability at most `exp (−2t² / n)` for `t ≥ 0` and any positive
site cap `n ≥ |U|`. The masks are drawn on the ambient host, including sites outside `U`. -/
theorem indep_tail_of_marginals {Ω U : Finset ℕ} (hU : U ⊆ Ω) (G : SimpleGraph ℕ)
    (p : unitInterval) {a t n : ℝ}
    (ha : ∀ sel, Selection G U sel → ∑ v ∈ U, marg U (1 - (p : ℝ)) sel v ≤ a)
    (ht : 0 ≤ t) (hn : 0 < n) (hcap : (U.card : ℝ) ≤ n) :
    (deletionLaw Ω p).real
        {ω | a + t ≤ ((G.induce ((U \ deleted Ω ω : Finset ℕ) : Set ℕ)).indepNum : ℝ)} ≤
      Real.exp (-2 * t ^ 2 / n) := by
  obtain ⟨sel, hsel, _, heq⟩ := exists_selection_indep_mean G U (1 - (p : ℝ))
  exact tail_of_bern_le hU p (fun S => ((G.induce (S : Set ℕ)).indepNum : ℝ))
    (fun S _ v _ => indepNum_induce_bounded_differences G S v) (heq ▸ ha sel hsel) ht hn hcap

end

end ErdosSwarm.Erdos530Marginal
