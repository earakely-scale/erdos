import ErdosSwarm

/-! Root-import checks for the one-leaf independence tail of the marginal plan. -/

open Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Marginal
open ErdosSwarm.Erdos530Gap78 (card_le_indepNum_induce exists_indep_card_eq)
open scoped Classical

noncomputable section

example {Ω U : Finset ℕ} (hU : U ⊆ Ω) (G : SimpleGraph ℕ) (p : unitInterval) {a t n : ℝ}
    (ha : ∀ sel, Selection G U sel → ∑ v ∈ U, marg U (1 - (p : ℝ)) sel v ≤ a)
    (ht : 0 ≤ t) (hn : 0 < n) (hcap : (U.card : ℝ) ≤ n) :
    (deletionLaw Ω p).real
        {ω | a + t ≤ ((G.induce ((U \ deleted Ω ω : Finset ℕ) : Set ℕ)).indepNum : ℝ)} ≤
      Real.exp (-2 * t ^ 2 / n) :=
  indep_tail_of_marginals hU G p ha ht hn hcap

-- An empty live set permits a positive cap and a strictly subunit tail bound.
example (Ω : Finset ℕ) (G : SimpleGraph ℕ) (p : unitInterval) :
    (deletionLaw Ω p).real
        {ω | (1 : ℝ) ≤
          ((G.induce (((∅ : Finset ℕ) \ deleted Ω ω : Finset ℕ) : Set ℕ)).indepNum : ℝ)} ≤
      Real.exp (-2 / 3) := by
  simpa using indep_tail_of_marginals (empty_subset Ω) G p (a := 0) (t := 1) (n := 3)
    (by simp) (by norm_num) (by norm_num) (by norm_num)

-- The two live vertices are adjacent. The third host vertex has no effect on the event.
private abbrev live : Finset ℕ := {2, 5}
private abbrev ambient : Finset ℕ := {2, 5, 11}
private def width (S : Finset ℕ) : ℝ := ((⊤ : SimpleGraph ℕ).induce (S : Set ℕ)).indepNum

private theorem width_eq (S : Finset ℕ) : width S = if S.Nonempty then 1 else 0 := by
  obtain ⟨J, _, hind, hcard⟩ := exists_indep_card_eq (⊤ : SimpleGraph ℕ) S
  have hle : J.card ≤ 1 := card_le_one.mpr fun x hx y hy => by
    by_contra hne
    exact hind hx hy hne ((SimpleGraph.top_adj x y).mpr hne)
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [width]
  · obtain ⟨v, hv⟩ := hS
    have hlo := card_le_indepNum_induce (G := (⊤ : SimpleGraph ℕ))
      (singleton_subset_iff.mpr hv) (by simp [SimpleGraph.IsIndepSet])
    have hone : (SimpleGraph.induce (S : Set ℕ) (⊤ : SimpleGraph ℕ)).indepNum = 1 :=
      le_antisymm (hcard ▸ hle) (by simpa using hlo)
    rw [if_pos (show S.Nonempty from ⟨v, hv⟩), width, hone, Nat.cast_one]

example (p : unitInterval) :
    (deletionLaw ∅ p).real {ω | 1 ≤ width ((∅ : Finset ℕ) \ deleted ∅ ω)} = 0 := by
  simp [width_eq, show ¬ (1 : ℝ) ≤ 0 by norm_num]

private theorem bern_width (b : ℝ) : bern live b width = 1 - (1 - b) ^ 2 := by
  unfold bern
  rw [show live.powerset = {∅, {2}, {5}, live} by decide,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  norm_num [width_eq, live]
  ring

private theorem edge_event (p : unitInterval) :
    (deletionLaw ambient p).real {ω | 1 ≤ width (live \ deleted ambient ω)} = 1 - (p : ℝ) ^ 2 := by
  calc
    _ = bern live (1 - (p : ℝ)) (fun S => if 1 ≤ width S then 1 else 0) :=
      prob_retained_event_eq_bern (by decide : live ⊆ ambient) p (fun S => 1 ≤ width S)
    _ = bern live (1 - (p : ℝ)) width := by
      apply bern_congr
      intro S _
      by_cases h : S.Nonempty <;> simp [width_eq, h]
    _ = _ := by rw [bern_width, sub_sub_cancel]

-- With deletion probability 3/4, the independence number equals one with probability 7/16.
-- Its mean is also 7/16, so deviation 9/16 is exactly the event computed above.
example :
    let p : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩
    bern live (1 - (p : ℝ)) width = 7 / 16 ∧
      (deletionLaw ambient p).real {ω | 1 ≤ width (live \ deleted ambient ω)} = 7 / 16 ∧
      (7 : ℝ) / 16 ≤ Real.exp (-(81 / 256)) := by
  intro p
  have hmean : bern live (1 - (p : ℝ)) width = 7 / 16 := by rw [bern_width]; norm_num [p]
  have hprob := edge_event p
  norm_num [p] at hprob
  refine ⟨hmean, hprob, ?_⟩
  have hsel (sel) (hs : Selection (⊤ : SimpleGraph ℕ) live sel) :
      ∑ v ∈ live, marg live (1 - (p : ℝ)) sel v ≤ 7 / 16 := by
    rw [sum_marg_eq_bern_card hs, ← hmean]
    apply bern_mono live (sub_nonneg.mpr p.2.2) (sub_le_self _ p.2.1)
    intro S hS
    change ((sel S).card : ℝ) ≤ (((⊤ : SimpleGraph ℕ).induce (S : Set ℕ)).indepNum : ℝ)
    exact_mod_cast card_le_indepNum_induce (hs S hS).1 (hs S hS).2
  have ht := indep_tail_of_marginals (by decide : live ⊆ ambient) ⊤ p (a := 7 / 16)
    (t := 9 / 16) (n := 2) hsel (by norm_num) (by norm_num) (by norm_num [live])
  change (deletionLaw ambient p).real
    {ω | 7 / 16 + 9 / 16 ≤ width (live \ deleted ambient ω)} ≤ _ at ht
  norm_num at ht
  rwa [hprob] at ht

-- The same event has exact probability one at deletion zero and zero at deletion one.
example :
    (deletionLaw ambient 0).real {ω | 1 ≤ width (live \ deleted ambient ω)} = 1 ∧
      (deletionLaw ambient 1).real {ω | 1 ≤ width (live \ deleted ambient ω)} = 0 := by
  exact ⟨by simpa using edge_event 0, by simpa using edge_event 1⟩

/-- info: 'ErdosSwarm.Erdos530Marginal.indep_tail_of_marginals' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Marginal.indep_tail_of_marginals

end
